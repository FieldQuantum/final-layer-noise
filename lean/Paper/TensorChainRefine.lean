import Paper.TensorChainScans
import Paper.TensorChainOracle

/-!
# Refinement by explicitly counted scans and digit reads

This version walks the layer list for each lookup, scans every gate for
incidence and column membership, and extracts the necessary time digits by
arithmetic. Its computed value agrees with the charged evaluator. Its charge
is bounded by that evaluator's full-pass budget, including the cases of
empty layers and idle sites.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.ReadoutSeeds Paper.TensorCost
open Paper.FinitePrecision Paper.OracleInput Paper.Sampler

variable {L d r : ℕ}

private theorem chargedProd_le {α : Type*} (l : List α) (f : α → GaussianInt × ℕ)
    (B : ℕ) (h : ∀ a, (f a).2 ≤ B) :
    (chargedProd (l.map f)).2 ≤ (B+1)*l.length := by
  induction l with
  | nil => simp [chargedProd]
  | cons x l ih =>
    simp only [List.map_cons, chargedProd, List.length_cons, Nat.mul_succ]
    exact (Nat.add_le_add (Nat.add_le_add_right (h x) 1) ih).trans_eq (Nat.add_comm _ _)

/-- One time slice, retaining the gates assigned to the present column. -/
def probeGates (tab : Table L) (j : ℕ) (p : Site L → Probe tab.length)
    (t : Fin tab.length) : GaussianInt × ℕ :=
  let l := getLayer tab t
  let z := filterPass (fun g => decide ((owner g).val = j)) l.1
  let gs := chargedProd (z.1.map fun g => probeGate t g (p g.1) (p g.2.1))
  (gs.1, gs.2 + z.2 + l.2 + 16)

theorem probeGates_value (tab : Table L) (j : ℕ) (p : Site L → Probe tab.length)
    (t : Fin tab.length) :
    (probeGates tab j p t).1 = ((slice tab.get j t).map
      (fun g => gate t g (values (p g.1)) (values (p g.2.1)))).prod := by
  simp only [probeGates, getLayer_spec, filterPass_spec, chargedProd_value, List.map_map,
    Function.comp_def, probeGate_value, slice]

theorem probeGates_cost (tab : Table L) (j : ℕ) (p : Site L → Probe tab.length)
    (hp : ∀ v, Probe.Bounded L (p v)) (t : Fin tab.length) :
    (probeGates tab j p t).2 ≤ (gateCost L tab.length+1) * (slice tab.get j t).length +
      8*(tab.get t).length + tab.length + 16 := by
  simp only [probeGates, getLayer_spec, filterPass_spec, slice]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (chargedProd_le _ _ _ fun g => probeGate_cost t g _ _ (hp _) (hp _)) _) t.isLt) _

private theorem allGates_cost (tab : Table L) (j : ℕ) (p : Site L → Probe tab.length)
    (hp : ∀ v, Probe.Bounded L (p v)) :
    (chargedProd (List.ofFn (probeGates tab j p))).2 ≤
      (gateCost L tab.length+1)*columnCount tab.get j +
      8*tab.flatten.length + tab.length*(tab.length+16) + tab.length := by
  rw [chargedProd_ofFn]
  apply Nat.add_le_add_right
  apply (sum_le_sum (s := univ) (fun t _ => probeGates_cost tab j p hp t)).trans
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, getSum]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, columnCount]
  exact le_of_eq (by ring)

variable (tab : Table L) (A : Finset (Site L)) (w : ℕ) (i : Site L)
  (x : Site L → Bool) (s : Bool) (j : ℕ) (a b : Fin (dim w tab.length i))

/-- Current or next column, addressed by the site of the gate endpoint. -/
def probeAt (v : Site L) : Probe tab.length :=
  digitAt w tab.length i (if v.2.val = j then a else b) v.1

def probeColumn : GaussianInt × ℕ :=
  let wires := if hj : j < L then chargedProd (List.ofFn fun r : Fin L =>
      probeWire tab A i x s (r, ⟨j,hj⟩) (digitAt w tab.length i a r))
    else (1, 0)
  let gates := chargedProd (List.ofFn (probeGates tab j (probeAt tab w i j a b)))
  (wires.1*gates.1, wires.2 + gates.2 + 1 + 8*L + 64)

theorem probeColumn_value :
    plain (probeColumn tab A w i x s) = kernel tab.get A w i x s := by
  funext j a b
  by_cases h : j < L <;>
    simp only [plain, probeColumn, chargedProd_value, List.map_ofFn, List.prod_ofFn,
      Function.comp_def, probeGates_value, probeWire_value, probeAt, digitAt_values, kernel,
      column, adjacent, h, ↓reduceDIte]

private theorem allWires_cost (hj : j < L) :
    (chargedProd (List.ofFn fun r : Fin L =>
      probeWire tab A i x s (r, ⟨j,hj⟩) (digitAt w tab.length i a r))).2 ≤
      L*(wireCost L tab.length tab.flatten.length+1) := by
  rw [chargedProd_ofFn]
  apply le_trans (b := (∑ _r : Fin L, wireCost L tab.length tab.flatten.length) + L)
  · exact Nat.add_le_add_right (sum_le_sum fun r _ =>
      probeWire_cost tab A i x s _ _ (digitAt_bounded _ _ _ _ r)) _
  · simp [Nat.mul_succ]

theorem probeColumn_cost (hj : j < L) :
    (probeColumn tab A w i x s j a b).2 ≤
      (chargedKernel tab.get A w i x s j a b).2 := by
  have hw := allWires_cost tab A w i x s j a hj
  have hg := allGates_cost tab j (probeAt tab w i j a b)
    (fun _ => digitAt_bounded _ _ _ _ _)
  simp only [probeColumn, dif_pos hj, chargedKernel, List.ofFn_get]
  rw [chargedColumn_cost _ _ _ (ω := wireCost L tab.length tab.flatten.length)
    (β := gateCost L tab.length) (fun _ _ => rfl) (fun _ _ _ _ => rfl) _ _ _ _ hj]
  unfold scanCost
  omega

/-- A full query on an already selected cone, using the concrete scans. -/
def scannedEvent : ℕ × ℕ :=
  let z := chargedTransfer (probeColumn tab A w i x s) L
  (z.1.re.natAbs, z.2 + setupCost (dim w tab.length i) L tab.length tab.flatten.length)

theorem scannedEvent_value :
    (scannedEvent tab A w i x s).1 = (selectedEvent tab A w i x s).1 := by
  simp only [scannedEvent, selectedEvent, chargedTransfer_value, probeColumn_value,
    chargedKernel_value]

theorem scannedEvent_cost :
    (scannedEvent tab A w i x s).2 ≤ (selectedEvent tab A w i x s).2 := by
  simp only [scannedEvent, selectedEvent, chargedTransfer_cost]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact sum_le_sum fun j hj => sum_le_sum fun b _ => sum_le_sum fun a _ =>
    probeColumn_cost tab A w i x s j a b (mem_range.mp hj)

/-- A selected physical cone with general signed approximation answers.
The scans give the same numerator and fit the previous word budget. -/
theorem scannedEvent_spec {U : Gates L d} {ls : Table L} (h : Accurate U r ls)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (x : Site L → Bool) (s : Bool) :
    let B := context T w i
    let z := scannedEvent (cone ls B i) B w i x s
    z.1 = numerator (queries ls B i) B i x s ∧ z.2 ≤ queryBudget (dim w d i) L d :=
  ⟨(scannedEvent_value _ _ _ _ _ _).trans (event_context_eq h T w i x s),
    (scannedEvent_cost _ _ _ _ _ _).trans (event_cost h T w i x s)⟩

end Paper.TensorChain
