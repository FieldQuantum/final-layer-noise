import Paper.CycleColumnsBinary
import Paper.OperationalCostEvent

/-!
# SM S2. Paying for mixed-radix history reads

The binary kernel passes histories as functions. The surrounding wire
and gate budgets pay for the calls to those functions. We count both
endpoints, every idle comparison even on an occupied wire, and both
copies at each gate even if their shared digits are read twice.

The following sums only inspect the existing evaluator's charges.
They require no change in the evaluator or in its access pattern.
-/
set_option autoImplicit false

namespace Paper.ReleaseReaderCharge
open Finset FinalLayer Paper.Circuit Paper.TensorChain Paper.TensorCost Paper.IntegerQuery
open Paper.ReadoutSeeds (Table context)
open Paper.OracleInput (cone)
variable {L d w W D : ℕ}

/-- A complete wire pass. Each time comparison reads two adjacent digits. -/
def reads (q : Probe d) : ℕ :=
  (q 0).2 + (q (Fin.last d)).2 + ∑ t : Fin d, ((q t.castSucc).2 + (q t.succ).2)

private theorem reads_le (i : Site L) (k : Fin (dim w d i)) (v : Fin L)
    (h : ReaderFits w d i W) :
    reads (bitRead W w d i k v) ≤ (2*d+2)*digitCost L d * opCost W := by
  have hc := fun t => bitRead_cost i k v t h
  unfold reads
  apply (Nat.add_le_add (Nat.add_le_add (hc 0) (hc (Fin.last d)))
    (sum_le_card_nsmul _ _ _ (fun t _ => Nat.add_le_add (hc t.castSucc) (hc t.succ)))).trans
  rw [card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

/-- The same values at a uniform accounting rate. A zero rate leaves
only the list and membership scans, tests, and Boolean products. -/
def rate (q : Probe d) (c : ℕ) : Probe d := fun t => ((q t).1, c)

private theorem scan_split (tab : Table L) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (q : Probe tab.length) (c : ℕ) :
    (probeWire tab A i x s v (rate q 0)).2 + (2*tab.length+2)*c =
      (probeWire tab A i x s v (rate q c)).2 := by
  simp only [probeWire, chargedProd_ofFn, probeIdle, rate, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Bit costs returned by the actual reader, with the remaining wire
operations at the indexed-RAM word tariff. -/
def wireBill (W : ℕ) (tab : Table L) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (q : Probe tab.length) : ℕ :=
  (probeWire tab A i x s v (rate q 0)).2 * opCost W + reads q

theorem wire_cost (tab : Table L) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) (v : Site L) (k : Fin (dim w tab.length i))
    (h : ReaderFits w tab.length i W) :
    let q := bitRead W w tab.length i k v.1
    let z := bitWire W tab.get A i x s v (bitHistory W w tab.length i k v.1)
    (probeWire tab A i x s v (rate q 0)).1 = z.1 ∧ wireBill W tab A i x s v q ≤ z.2 := by
  intro q z
  refine ⟨(probeWire_value _ _ _ _ _ _ _).trans
    (bitWire_refines (W := W) tab.get A i x s v (bitHistory W w tab.length i k v.1)).1.symm, ?_⟩
  have hp := probeWire_cost tab A i x s v (rate q (digitCost L tab.length)) (fun _ => le_rfl)
  rw [← scan_split] at hp
  have hh := Nat.mul_le_mul_right (opCost W) hp
  rw [Nat.add_mul] at hh
  simp only [z, bitWire, List.ofFn_get]
  exact (Nat.add_le_add_left (reads_le i k v.1 h) _).trans hh

/-- Four gate endpoints, each returning a pair of copy digits. -/
def endpoints (t : Fin d) (p q : Probe d) : ℕ :=
  (p t.castSucc).2 + (q t.castSucc).2 + (p t.succ).2 + (q t.succ).2

/-- The evaluator's own conjugation and multiplication costs are left
intact. The two matrix entries may fetch their digits separately. -/
def gateBill (W : ℕ) (t : Fin d) (g : WordGate L) (u v : Probe d) : ℕ :=
  let p := (u t.castSucc).1
  let q := (v t.castSucc).1
  let r := (u t.succ).1
  let s := (v t.succ).1
  let c := Bit.gstar W (asGI (g.2.2 (r.2,s.2) (p.2,q.2)))
  let z := Bit.gmul W (asGI (g.2.2 (r.1,s.1) (p.1,q.1))) c.1
  c.2 + z.2 + (2*endpoints t u v + 62*opCost W)

def access (W w d : ℕ) (i : Site L) (j : ℕ) (a b : Fin (dim w d i)) (v : Site L) : Probe d :=
  bitRead W w d i (if v.2.val = j then a else b) v.1

theorem gate_cost (i : Site L) (j : ℕ) (a b : Fin (dim w d i)) (t : Fin d)
    (g : WordGate L) (h : ReaderFits w d i W) :
    let q := access W w d i j a b
    gateBill W t g (q g.1) (q g.2.1) ≤
      (bitGate W t g (bitAdjacent W w d i j a b g.1) (bitAdjacent W w d i j a b g.2.1)).2 := by
  intro q
  have hc (v : Site L) (y : Fin (d+1)) : (q v y).2 ≤ digitCost L d * opCost W :=
    bitRead_cost i _ _ _ h
  have he := Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (hc g.1 t.castSucc) (hc g.2.1 t.castSucc))
    (hc g.1 t.succ)) (hc g.2.1 t.succ)
  refine Nat.add_le_add_left ?_ _
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left 2 he) (62*opCost W)).trans
  exact le_of_eq (by ring)

private theorem prod_le {α : Type*} (W : ℕ) (c : α → ℕ) (f : α → GaussianInt × ℕ)
    (h : ∀ a, c a ≤ (f a).2) (l : List α) :
    (l.map c).sum ≤ (bitProd W (l.map f)).2 := by
  induction l with
  | nil => simp [bitProd]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, bitProd]
    exact Nat.add_le_add ((h a).trans (Nat.le_add_right _ _)) ih

private theorem prod_fin_le {n : ℕ} (W : ℕ) (c : Fin n → ℕ) (f : Fin n → GaussianInt × ℕ)
    (h : ∀ a, c a ≤ (f a).2) :
    ∑ a, c a ≤ (bitProd W (List.ofFn f)).2 := by
  simpa only [List.map_ofFn, Function.comp_id, List.sum_ofFn] using
    prod_le W c f h (List.ofFn id)

variable (tab : Table L) (A : Finset (Site L)) (w : ℕ) (i : Site L)
  (x : Site L → Bool) (s : Bool) (j : ℕ) (a b : Fin (dim w tab.length i))

/-- Gate fees in an actual filtered layer, with the column choice made
separately for each endpoint. The list sum retains multiplicities. -/
def layerBill (W : ℕ) (t : Fin tab.length) : ℕ :=
  let q := access W w tab.length i j a b
  ((slice tab.get j t).map fun g => gateBill W t g (q g.1) (q g.2.1)).sum

/-- Locate each layer and charge its full filter pass, including rejected
occurrences. The other terms are the word tariffs for loop control. -/
def filterBill : ℕ :=
  (∑ t : Fin tab.length,
    let l := getLayer tab t
    let z := filterPass (fun g => decide ((owner g).val = j)) l.1
    z.2 + l.2 + 16) + 8*L + 64

theorem filter_cost : filterBill tab j ≤ scanCost L tab.length tab.flatten.length := by
  have h := sum_le_sum (s := univ) (fun t (_ : t ∈ (univ : Finset (Fin tab.length))) =>
    Nat.add_le_add_right (Nat.add_le_add_left t.isLt (8*(tab.get t).length)) 16)
  simp only [filterBill, getLayer_spec, filterPass_spec]
  apply (Nat.add_le_add_right (Nat.add_le_add_right h _) _).trans
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, getSum]
  simp only [scanCost, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

/-- The paid wire and gate calls in one kernel entry, plus its filter
and loop budget. The product folds have their own arithmetic charges. -/
def kernelBill (W : ℕ) : ℕ :=
  let wires := if hj : j < L then ∑ v : Fin L,
    wireBill W tab A i x s (v, ⟨j,hj⟩) (bitRead W w tab.length i a v) else 0
  wires + (∑ t, layerBill tab w i j a b W t) +
    filterBill tab j * opCost W

theorem kernel_cost (h : ReaderFits w tab.length i W) :
    kernelBill tab A w i x s j a b W ≤ (bitKernel tab.get A w i x s W j a b).2 := by
  have hg : (∑ t, layerBill tab w i j a b W t) ≤ (bitGateRows tab.get w i j a b W).2 := by
    apply prod_fin_le
    intro t
    exact prod_le W _ _ (fun g => gate_cost i j a b t g h) (slice tab.get j t)
  simp only [kernelBill, bitKernel, List.ofFn_get]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (filter_cost tab j))
  apply le_trans _ (Nat.le_add_right _ _)
  refine Nat.add_le_add ?_ hg
  by_cases hj : j < L
  · simp only [bitWires, dif_pos hj]
    exact prod_fin_le W _ _ (fun v => (wire_cost tab A i x s (v,⟨j,hj⟩) a h).2)
  · simp only [dif_neg hj, Nat.zero_le]

private theorem dot_le (W : ℕ) (u : Fin D → GaussianInt) (v : Fin D → GaussianInt × ℕ) :
    (∑ a, (v a).2) ≤ (bitDot W D u v).2 := by
  induction D with
  | zero => simp [bitDot]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,bitDot]
    exact (Nat.add_le_add_right (ih (fun a => u a.castSucc) (fun a => v a.castSucc)) _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem forward_le (W : ℕ) (M : CostMatrix D) (n : ℕ) :
    (∑ j ∈ range n, ∑ b, ∑ a, (M j a b).2) ≤ (bitForward W M n).2 := by
  induction n with
  | zero => simp [bitForward]
  | succ n ih =>
    rw [sum_range_succ,bitForward]
    simp only [Vector.getElem_ofFn, Fin.eta]
    exact Nat.add_le_add ih (sum_le_sum fun _ _ => dot_le W _ _)

/-- All forward columns, all output coordinates and all summands of
each dot product. No sharing of a reader over distinct entries is needed. -/
def queryBill (W : ℕ) : ℕ :=
  (∑ j ∈ range L, ∑ b, ∑ a, kernelBill tab A w i x s j a b W) +
    setupCost (dim w tab.length i) L tab.length tab.flatten.length * opCost W

theorem selected_cost (h : ReaderFits w tab.length i W) :
    queryBill tab A w i x s W ≤ (bitSelected W tab A w i x s).2 := by
  have hf := forward_le W (bitKernel tab.get A w i x s W) L
  apply Nat.add_le_add_right
  refine le_trans ?_ (hf.trans (Nat.le_add_right _ _))
  exact sum_le_sum fun j _ => sum_le_sum fun b _ => sum_le_sum fun a _ =>
    kernel_cost tab A w i x s j a b h

open Paper.OperationalCost (slots overhead event_simulates)

/-- A physical query with either outcome, an arbitrary record and an
arbitrary prescribed matching order. The entry fees, setup, and actual
indexed-loop surcharge fit together in the operational counter. -/
theorem event_cost {σ : ℕ → Fin 4} {r : ℕ} {ls : Table L} {U : CycleCircuit.Gates σ L d}
    (h : CyclePrecision.Accurate U r ls) (T : Finset (Site L)) (hw : w ≤ L)
    (i : Site L) (x : Site L → Bool) (s : Bool) (b : ℕ) :
    let W := digitsIn L d r b
    let B := context T w i
    let tab := cone ls B i
    let D := dim w tab.length i
    let y := OperationalCost.event W tab B w i x s
    y.1 = numerator (ReadoutSeeds.queries ls B i) B i x s ∧
    queryBill tab B w i x s W + (slots D L + D)*overhead W ≤ y.2 ∧
    y.2 ≤ 3 * queryBudgetBits (stripDim L d w) L d r b := by
  intro W B tab D y
  have he := CycleColumns.binary_query h T hw i x s b
  have hp := event_simulates W tab B w i x s
  have hl : tab.length = d := ((CycleColumns.table_bounds h).selected B i).depth
  have hr : ReaderFits w tab.length i W := by
    rw [hl]
    exact reader_sizes w d r b i hw
  refine ⟨hp.1.trans he.1, ?_, hp.2.trans (Nat.mul_le_mul_left _ he.2)⟩
  unfold y
  rw [OperationalCost.event_eq]
  exact Nat.add_le_add_right (selected_cost tab B w i x s hr) _

end Paper.ReleaseReaderCharge
