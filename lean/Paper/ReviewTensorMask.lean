import Paper.ReviewTensorCoupling

/-!
# Independent masks and a common subsequent sampler

The mask is a set, so equality tests every membership bit. The same
independent site uniforms realize the two product laws for any pair of
rates, in either order, including the endpoints.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer

variable {V : Type} [Fintype V]

def flags (g : ℝ) (u : V → ℝ) := univ.filter fun i => u i < g

theorem flags_event (g : ℝ) (S : Finset V) :
    {u | flags g u = S} = Set.univ.pi (fun i : V => {v | v < g ↔ i ∈ S}) := by
  ext u
  simp only [Set.mem_setOf_eq, flags, Finset.ext_iff, mem_filter, mem_univ, true_and,
    Set.mem_pi, Set.mem_univ, forall_true_left]

theorem flags_fibers (g : ℝ) : Fibers (flags (V := V) g) := by
  intro S
  rw [flags_event g S]
  apply MeasurableSet.univ_pi
  intro i
  by_cases h : i ∈ S
  · simp only [h, iff_true]
    exact measurableSet_Iio
  · simp only [h, iff_false]
    exact measurableSet_Iio.compl

variable [DecidableEq V]

theorem flags_law {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    law (independent V) (flags g) = maskWeight g := by
  funext S
  rw [law, flags_event g S, measureReal_def, independent, Measure.pi_pi, ENNReal.toReal_prod]
  have hc (i : V) :
      unitDraw.real {v | v < g ↔ i ∈ S} = if i ∈ S then g else 1-g := by
    by_cases h : i ∈ S
    · simpa only [h, iff_true, if_true] using below hg
    · simp only [h, iff_false, if_false]
      change unitDraw.real {v | v < g}ᶜ = _
      rw [measureReal_compl (show MeasurableSet {v | v < g} from measurableSet_Iio), measureReal_univ_eq_one, below hg]
  change (∏ i, unitDraw.real {v | v < g ↔ i ∈ S}) = _
  simp_rw [hc]
  rw [prod_ite, filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter, prod_const, prod_const]
  rfl

/-- The two intermediate inequalities and the exact single-coordinate rate
in the coupling bound for masks. -/
theorem mask_coupling {g h : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    let P := independent V
    let E := {u : V → ℝ | flags g u ≠ flags h u}
    let D := fun i => {u : V → ℝ | ¬(u i < g ↔ u i < h)}
    tv (maskWeight (I := V) g) (maskWeight h) ≤ P.real E ∧
      P.real E ≤ ∑ i, P.real (D i) ∧
      (∑ i, P.real (D i)) = Fintype.card V * |g-h| := by
  intro P E D
  refine ⟨?_, ?_, ?_⟩
  · rw [← flags_law hg, ← flags_law hh]
    exact tv_coupled P (flags_fibers _) (flags_fibers _)
  · have he : E = ⋃ i, D i := by
      ext u
      simp only [E, D, Set.mem_setOf_eq, ne_eq, flags, Finset.ext_iff, mem_filter, mem_univ,
        true_and, not_forall, Set.mem_iUnion]
    rw [he]
    exact measureReal_iUnion_fintype_le D
  · have he (i) : P.real (D i) = |g-h| :=
      (coordinate_law i {v | ¬(v < g ↔ v < h)}).trans (threshold_mismatch hg hh)
    simp only [he, sum_const, card_univ, nsmul_eq_mul]

/-- All downstream stochastic decisions, including rounded ones, use the
same kernel. The mismatch charge is paid exactly once. -/
theorem mask_budget {Y : Type} [Fintype Y] {g h ε : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hn : 0 < Fintype.card V) (he : |g-h| ≤ ε / (16 * Fintype.card V))
    {K : Finset V → Y → ℝ} (hK : Stochastic K) :
    tv (push (maskWeight g) K) (push (maskWeight h) K) ≤ ε/16 := by
  have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  obtain ⟨h₁, h₂, h₃⟩ := mask_coupling (V := V) hg hh
  refine (tv_push _ _ hK).trans <| h₁.trans <| (h₂.trans_eq h₃).trans ?_
  refine (mul_le_mul_of_nonneg_left he hn'.le).trans_eq ?_
  field_simp
  ring

end
end Paper.ReviewTensor
