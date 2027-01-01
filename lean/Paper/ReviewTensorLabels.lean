import Paper.ReviewTensorThresholds

/-!
# Label coupling and the exact-rate comparison

The comparison charges the local approximation before invoking the common
kernel. The latter may perform an arbitrary rounded retained simulation.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer

variable {m : ℕ} {F G : Fin m → ℝ}

theorem choices_disagree (hm : ∀ j, F j ∈ Set.Icc (0 : ℝ) 1)
    (hn : ∀ j, G j ∈ Set.Icc (0 : ℝ) 1) :
    unitDraw.real {u | pick F u ≠ pick G u} ≤ ∑ j, |F j - G j| := by
  let E := fun j => {u | ¬(u < F j ↔ u < G j)}
  have hs : {u | pick F u ≠ pick G u} ⊆ ⋃ j, E j := by
    intro u hu
    by_contra hc
    have he (j : Fin m) : u < F j ↔ u < G j :=
      Classical.byContradiction fun h => hc (Set.mem_iUnion.mpr ⟨j, h⟩)
    apply hu
    apply Fin.ext
    unfold pick
    simp only
    apply congrArg Finset.card
    apply filter_congr
    intro j _
    exact (not_lt.symm.trans (not_congr (he j))).trans not_lt
  refine (measureReal_mono hs).trans <| (measureReal_iUnion_fintype_le E).trans_eq ?_
  exact sum_congr rfl fun j _ => threshold_mismatch (hm j) (hn j)

theorem single_choice {R : Fin m → ℝ} {δ : ℝ} (hF : Monotone F)
    (hm : ∀ j, F j ∈ Set.Icc (0 : ℝ) 1) (he : ∀ j, |F j - R j| ≤ δ) :
    unitDraw.real {u | pick F u ≠ pick (repair R) u} ≤ m * δ := by
  refine (choices_disagree hm (repair_mem _)).trans ?_
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => repair_error hF hm he j)

variable {V : Type} [Fintype V]

def choices (F : V → Fin m → ℝ) (u : V → ℝ) : V → Fin (m+1) :=
  fun i => pick (F i) (u i)

omit [Fintype V] in
theorem choices_event (F : V → Fin m → ℝ) (j : V → Fin (m+1)) :
    {u | choices F u = j} = Set.univ.pi (fun i => {v | pick (F i) v = j i}) := by
  ext u
  simp only [Set.mem_setOf_eq, choices, funext_iff, Set.mem_pi, Set.mem_univ,
    forall_true_left]

theorem choices_fibers {F : V → Fin m → ℝ} (hF : ∀ i, Monotone (F i)) :
    Fibers (choices F) := by
  intro j
  rw [choices_event]
  exact MeasurableSet.univ_pi fun i => pick_fibers (hF i) _

theorem choices_law (F : V → Fin m → ℝ) (j : V → Fin (m+1)) :
    law (independent V) (choices F) j = ∏ i, law unitDraw (pick (F i)) (j i) := by
  rw [law, choices_event, measureReal_def, independent, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

variable [DecidableEq V] {Y : Type} [Fintype Y]

theorem labels_tv {F R : V → Fin m → ℝ} {δ : ℝ}
    (hF : ∀ i, Monotone (F i)) (hm : ∀ i j, F i j ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ i j, |F i j - R i j| ≤ δ)
    {K : (V → Fin (m+1)) → Y → ℝ} (hK : Stochastic K) :
    tv (push (law (independent V) (choices F)) K)
      (push (law (independent V) (choices (fun i => repair (R i)))) K)
        ≤ Fintype.card V * (m * δ) := by
  refine (tv_push _ _ hK).trans <| (tv_coupled (independent V)
    (choices_fibers hF) (choices_fibers (fun i => repair_mono (R i)))).trans ?_
  refine (mismatch_union (fun i => pick (F i)) (fun i => pick (repair (R i)))).trans ?_
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => single_choice (hF i) (hm i) (he i))

/-- Keep the exact rate in the ideal-versus-implemented kernel error.
Only the second term changes the label distribution. For a single label,
the threshold array is empty and its error is zero. -/
theorem labels_budget {F R : V → Fin m → ℝ} {ε : ℝ}
    (hn : 0 < Fintype.card V) (hε : 0 ≤ ε)
    (hF : ∀ i, Monotone (F i)) (hm : ∀ i j, F i j ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ i j, |F i j - R i j| ≤ ε / (16 * Fintype.card V * m))
    (A : (V → Fin (m+1)) → Y → ℝ)
    {K : (V → Fin (m+1)) → Y → ℝ} (hK : Stochastic K) :
    tv (push (law (independent V) (choices F)) A)
      (push (law (independent V) (choices (fun i => repair (R i)))) K)
        ≤ (∑ a, law (independent V) (choices F) a * tv (A a) (K a)) + ε/16 := by
  refine (tv_triangle _ (push (law (independent V) (choices F)) K) _).trans ?_
  refine add_le_add (tv_mix (fun _ => measureReal_nonneg) _ _)
    ((labels_tv hF hm he hK).trans ?_)
  by_cases hm' : m = 0
  · simp [hm']
    positivity
  have hp : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hp' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm'
  exact le_of_eq (by field_simp; ring)

end
end Paper.ReviewTensor
