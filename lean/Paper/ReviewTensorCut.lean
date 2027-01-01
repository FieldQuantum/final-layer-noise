import Paper.CycleColumnsExactCost
import Paper.TensorChainSplit

/-!
# Physical cut counts at the clipped light-cone height

A crossing is an occurrence in a selected layer. Repeated gates in
different layers are counted separately. The witnesses for the cut and
the transfer both use the actual selected matching layers.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.LightCone
open Paper.TensorChain Paper.CycleColumns Paper.CycleCircuit Paper.Strip

variable {σ : ℕ → Fin 4} {L d : ℕ}

/-- The two projectors sum to identity on the newly measured output. -/
theorem projector_sum (A : Finset (Site L)) (i : Site L) (x : Site L → Bool)
    (ψ : State (Site L)) :
    event A i x false ψ + event A i x true ψ = fun z =>
      if agreeOn A x ((configBoolEquiv (Site L)).symm z) then ψ z else 0 := by
  funext z
  cases h : (configBoolEquiv (Site L)).symm z i <;> simp [Strip.event, h]

theorem unmeasured (i : Site L) (x : Site L → Bool) (ψ : State (Site L)) :
    event ∅ i x false ψ + event ∅ i x true ψ = ψ := by
  rw [projector_sum]
  simp [agreeOn]

theorem strip_step (w r : ℕ) (i : Site L) :
    base w r i ≤ base w (r+1) i + 1 ∧
    min L (i.1.val + (r+1) + 1) ≤ min L (i.1.val + r + 1) + 1 ∧
    height w (r+1) i ≤ height w r i + 2 := by
  unfold height base
  omega

private theorem filter_subset {α : Type} {l : List α} {P Q : α → Bool}
    (h : ∀ g ∈ l, P g = true → Q g = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  have he : (l.filter P).filter Q = l.filter P := by
    apply List.filter_eq_self.mpr
    intro g hg
    obtain ⟨hm, hp⟩ := List.mem_filter.mp hg
    exact h g hm hp
  rw [← he, List.filter_filter,
    show (fun a => Q a && P a) = (fun a => P a && Q a) by funext; exact Bool.and_comm _ _,
    ← List.filter_filter]
  exact List.length_filter_le _ _

variable (U : Gates σ L d) (T : Finset (Site L)) (w : ℕ) (i : Site L)

theorem one_layer_cut (c : ℕ) (t : Fin d) :
    (((physical U T w i t).map fun g => (g.1, g.2.1)).filter (crosses c)).length ≤
      height w d i := by
  let ls := Exact.layout (physical U T w i)
  let P := fun g : IntegerQuery.WordGate L => crosses c (g.1, g.2.1)
  have he :
      (((physical U T w i t).map fun g => (g.1, g.2.1)).filter (crosses c)).length =
      ((ls t).filter P).length := by
    simp only [ls, Exact.layout, List.filter_map, List.length_map]
    rfl
  rw [he]
  refine le_trans ?_ (slice_length_le ls w i (c-1) t (physical_matching U T w i t)
    (fun g hg => (physical_support U T w i t g hg).2))
  unfold slice
  apply filter_subset
  intro g hg hc
  have h := (physical_support U T w i t g hg).1
  simp only [P, crosses, decide_eq_true_eq] at hc
  unfold gridDist at h
  simp only [decide_eq_true_eq, owner]
  rcases le_total g.1.2 g.2.1.2 with hp | hp
  · rw [min_eq_left hp]
    omega
  · rw [min_eq_right hp]
    omega

theorem total_cut (c : ℕ) :
    ((wires (selectedLayers U T w i)).filter (crosses c)).length ≤ d * height w d i := by
  rw [← physical_layers, wires, List.map_flatten, List.filter_flatten, List.length_flatten]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
  refine (sum_le_sum fun t _ => one_layer_cut U T w i c t).trans_eq ?_
  simp

theorem doubled_indices (c : ℕ) :
    let q := ((wires (selectedLayers U T w i)).filter (crosses c)).length
    2*q ≤ 2*d*height w d i ∧
    Fintype.card (Fin q → TwinLabel) ≤ 16^(d*height w d i) := by
  intro q
  have hc := total_cut U T w i c
  constructor
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 hc
  · rw [Fintype.card_fun, twinLabel_card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hc

/-- Both copies require only two bits per time and row. One transition
between two consecutive columns includes all assignments of both words
and all arithmetic for the matrix entries. -/
theorem column_enumeration (hd : 1 ≤ d) (x : Site L → Bool) (s : Bool)
    (j : ℕ) (hj : j < L) :
    let h := height w d i
    let D := dim w d i
    let M := Exact.entry (physical U T w i) (retainedWindow T w i) w i x s
    D = 2^(2*(d+1)*h) ∧ 2*(d+1)*h ≤ 4*d*h ∧
    2*(D*D) + (∑ b, ∑ a, (M j a b).2) ≤ 2^(20*d*h) := by
  intro h D M
  refine ⟨?_, Nat.mul_le_mul_right _ (by omega), ?_⟩
  · simpa [D, h] using dim_pow w d i 1
  · simp only [M, Exact.entry_cost]
    refine (one_column_arithmetic _ _ _ _ _ _ (physical_matching U T w i)
      (fun t g hg => (physical_support U T w i t g hg).2) hj).trans ?_
    rw [dim_pow]
    apply Nat.pow_le_pow_right (by decide)
    unfold h
    nlinarith

end
end Paper.ReviewTensor
