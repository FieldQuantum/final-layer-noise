import Paper.TensorChainArithmetic

/-!
# Exact complex gate transfer

The layer order and endpoints determine a template for reading adjacent
histories. Matrix entries are separate from that template. Each occurrence
is recovered by its first endpoint and layer, which is unambiguous for
a matching. This permits both copies of each exact complex tensor to be
contracted by the same column recurrence as the integer evaluator.
-/

set_option autoImplicit false
namespace Paper.TensorChain.Exact
open Finset FinalLayer Paper.Circuit Paper.Strip Paper.IntegerQuery Paper.TensorCost
open Paper.GatePrecision (entry encode coeff)
noncomputable section

abbrev Occ (L : ℕ) := Site L × Site L × Gate EdgeSpace
abbrev Physical (L d : ℕ) := Fin d → Layer L
abbrev Values := Gate EdgeSpace → EdgeSpace → EdgeSpace → ℂ
variable {L d : ℕ}

/-- Wires have no numerical gate content. -/
def endpoints (g : Occ L) : WordGate L := (g.1, g.2.1, fun _ _ => (0,0))

def layout (ls : Physical L d) : Layers L d := fun t => (ls t).map endpoints

def encoded (ls : Physical L d) (r : ℕ) : Layers L d := fun t => (ls t).map (entry r)

def actual : Values := fun U a b => U.val a b

def rounded (r : ℕ) : Values := fun U => coeff r (encode r U)

/-- One occurrence, including conjugation on the second copy. -/
def doubled (F : Values) (t : Fin d) (U : Gate EdgeSpace) (u v : Hist d) : ℂ :=
  F U ((u t.succ).1, (v t.succ).1) ((u t.castSucc).1, (v t.castSucc).1) *
    star (F U ((u t.succ).2, (v t.succ).2) ((u t.castSucc).2, (v t.castSucc).2))

theorem matching_iff (ls : Physical L d) (r : ℕ) (t : Fin d) :
    Matching (encoded ls r t) ↔ Matching (layout ls t) := by
  simp only [TensorCost.Matching, encoded, layout, List.pairwise_map, List.forall_mem_map,
    GatePrecision.entry, endpoints, Apart]

private theorem find_gate (l : Layer L) (hm : Matching (l.map endpoints))
    (g : Occ L) (hg : g ∈ l) :
    l.find? (fun k => k.1 == g.1) = some g := by
  induction l with
  | nil => contradiction
  | cons k l ih =>
    rw [List.map_cons] at hm
    rcases List.mem_cons.mp hg with rfl | hg
    · exact List.find?_cons_of_pos (by simp)
    · obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hm.2
      have hn : k.1 ≠ g.1 := (ha _ (List.mem_map_of_mem hg)).1
      rw [List.find?_cons_of_neg (by simpa using hn)]
      exact ih ⟨fun x hx => hm.1 _ (List.mem_cons_of_mem _ hx), hb⟩ hg

def readGate (ls : Physical L d) (F : Values) (t : Fin d) (g : WordGate L)
    (u v : Hist d) : ℂ :=
  match (ls t).find? (fun k => k.1 == g.1) with
  | none => 0
  | some k => doubled F t k.2.2 u v

variable (ls : Physical L d) (F : Values) (A : Finset (Site L)) (w : ℕ)
  (i : Site L) (x : Site L → Bool) (s : Bool)

theorem readGate_eq (t : Fin d) (hm : Matching (layout ls t)) (g : Occ L)
    (hg : g ∈ ls t) (u v : Hist d) :
    readGate ls F t (endpoints g) u v = doubled F t g.2.2 u v := by
  simp only [readGate, endpoints, find_gate (ls t) hm g hg]

def boundary (v : Site L) (u : Hist d) : ℂ :=
  GaussianInt.toComplex (wire (layout ls) A i x s v u)

def pathValue (h : Site L → Hist d) : ℂ :=
  (∏ v, boundary ls A i x s v (h v)) *
    ∏ t, ((ls t).map fun g => doubled F t g.2.2 (h g.1) (h g.2.1)).prod

def matrix : ℕ → Fin (dim w d i) → Fin (dim w d i) → ℂ :=
  column (layout ls) (boundary ls A i x s) (readGate ls F) w i

theorem matrix_sum (hm : ∀ t, Matching (layout ls t))
    (hn : ∀ t, ∀ g ∈ layout ls t, gridDist g.1 g.2.1 ≤ 1)
    (hs : ∀ t, ∀ g ∈ layout ls t, inside w d i g.1.1 ∧ inside w d i g.2.1.1) :
    (transfer (dim w d i) L (matrix ls F A w i x s)).1 =
      ∑ h, pathValue ls F A i x s h := by
  unfold matrix
  rw [transfer_column _ _ _ w i hn]
  · apply sum_congr rfl
    intro h _
    unfold factors pathValue
    refine congrArg (_ * ·) (prod_congr rfl fun t _ => ?_)
    rw [layout, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun g hg =>
      readGate_eq ls F t (hm t) g hg _ _)
  · intro v hv u hu
    have h (t : Fin d) (g : WordGate L) (hg : g ∈ layout ls t) :
        g.1 ≠ v ∧ g.2.1 ≠ v :=
      ⟨fun e => hv (e ▸ (hs t g hg).1), fun e => hv (e ▸ (hs t g hg).2)⟩
    rw [boundary, wire_idle _ _ _ _ _ _ _ h hu, map_zero]

end
end Paper.TensorChain.Exact
