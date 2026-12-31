import Paper.Seeded.BandMean

/-!
# Average the two comparison errors over the physical mask

In arXiv SM 'sm:bands', the block-order error uses random losses in earlier
rows. The row-order error can instead be estimated uniformly for every mask.
This module keeps those two hypotheses separate. Both estimates use the
same retained set and the same circuit measure. Enlarging the final sum to
all sites is justified by nonnegativity of the underlying residual norms.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandSum

open Finset MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.HaarMeasure Paper.Seeded.Sampler Paper.Seeded.SingleSiteConcrete
open Paper.Seeded.AdaptiveWindow Paper.Seeded.CoarseGrid Paper.Seeded.BandGeometry
open Paper.Seeded.FinitePrecision Paper.Seeded.GatePrecision

noncomputable section

/-- Expected block prediction error at i when i is retained. This formula
also gives a nonnegative extension to masks that discard i. -/
def blockMean (L d w : ℕ) (i : Site L) (S : Finset (Site L)) :=
  meanResidual L d ((univ \ S) ∩ blockPrefix d w i)
    ((univ \ S) ∩ earlier d w (bandRow d i)) i

/-- Expected row prediction error at i, with the same extension. -/
def rowMean (L d w : ℕ) (i : Site L) (S : Finset (Site L)) :=
  meanResidual L d (retainedWindow (univ \ S) w i)
    (((univ \ S) ∩ rowPrefix d w i) \ retainedWindow (univ \ S) w i) i

variable {L d : ℕ} {γ : ℝ}

private theorem weight_nonneg (hg : 0 ≤ γ) (hg' : γ ≤ 1) (S : Finset (Site L)) :
    0 ≤ maskWeight γ S :=
  mul_nonneg (pow_nonneg hg _) (pow_nonneg (sub_nonneg.mpr hg') _)

private theorem weight_sum (L : ℕ) (γ : ℝ) (r : ℝ) :
    (∑ S : Finset (Site L), maskWeight γ S * r) = r := by
  rw [← sum_mul, ← powerset_univ, mask_normalized, one_mul]

/-- Use the same outer mask sum for exact and encoded sampling. A single
additive budget is paid after averaging, not once for each possible mask. -/
theorem mask_sum (w : ℕ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (g : Site L → ℝ) (hb : ∀ i, (∑ S, maskWeight γ S * blockMean L d w i S) ≤ g i)
    (r : ℝ) (hr : ∀ i S, rowMean L d w i S ≤ r)
    (F : Finset (Site L) → ℝ) (e : ℝ)
    (h : ∀ S, F S ≤ (∑ i ∈ univ \ S, (blockMean L d w i S + rowMean L d w i S)) / 2 + e) :
    (∑ S, maskWeight γ S * F S) ≤ (∑ i, (g i + r)) / 2 + e := by
  calc
    _ ≤ ∑ S, maskWeight γ S *
          ((∑ i, (blockMean L d w i S + rowMean L d w i S)) / 2 + e) := by
      apply sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hg hg' S)
      refine (h S).trans (add_le_add (div_le_div_of_nonneg_right ?_ (by norm_num)) le_rfl)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => add_nonneg (BandMean.nonneg _ _ _ _ _) (BandMean.nonneg _ _ _ _ _))
    _ ≤ _ := by
      simp_rw [mul_add, ← mul_div_assoc, mul_sum]
      rw [sum_add_distrib, weight_sum, ← sum_div, sum_comm]
      refine add_le_add (div_le_div_of_nonneg_right (sum_le_sum ?_) (by norm_num)) le_rfl
      intro i _
      simp_rw [mul_add]
      rw [sum_add_distrib]
      refine add_le_add (hb i) (le_trans ?_ (weight_sum L γ r).le)
      exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hr i S) (weight_nonneg hg hg' S)

/-- SM 'sm:bands', sum the two mean residual estimates for the ideal
conditional transitions and the random mask. -/
theorem sum_tv (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w : ℕ)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (g : Site L → ℝ) (hb : ∀ i, (∑ S, maskWeight γ S * blockMean L d w i S) ≤ g i)
    (r : ℝ) (hr : ∀ i S, rowMean L d w i S ≤ r) :
    retainedError L d w γ ≤ (∑ i, (g i + r)) / 2 := by
  have h := mask_sum w hg hg' g hb r hr (maskError L d w) 0 (fun S => by
    rw [add_zero]
    exact BandMean.tv_bound hd hN (univ \ S) w)
  exact h.trans_eq (add_zero _)

/-- Same sum for the integer sampler with encoded gates and finite coin
words. The only additional cost in TV here is ε/2 for retained draws. -/
theorem sum_rounded_tv (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w : ℕ)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (g : Site L → ℝ) (hb : ∀ i, (∑ S, maskWeight γ S * blockMean L d w i S) ≤ g i)
    (r : ℝ) (hr : ∀ i S, rowMean L d w i S ≤ r) {ε : ℝ} (he : 0 < ε) :
    (∫ U, roundedTV L d w (coinBits (L * L) ε) γ U
       ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
      (∑ i, (g i + r)) / 2 + ε / 2 := by
  let b := coinBits (L * L) ε
  unfold roundedTV
  rw [integral_finset_sum _ fun S _ =>
    (integrable_gate_tv (univ \ S) w (L * L + b) b).const_mul _]
  simp_rw [integral_const_mul]
  exact mask_sum w hg hg' g hb r hr _ (ε / 2)
    (fun S => BandMean.rounded_tv_bound hd hN (univ \ S) w he)

open Paper.Seeded.MainTheorems

theorem rule_le_one (L d w : ℕ) (U : Gates L d)
    (q : WindowRule L) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    (∑ S : Finset (Site L), maskWeight γ S *
      tv (marginalDist (circuitBorn L d U) (univ \ S)) (q.law (univ \ S) w)) ≤ 1 := by
  refine le_trans (sum_le_sum ?_) (weight_sum L γ 1).le
  intro S _
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hg hg' S)
  exact tv_le_one_of_prob
    (sampler_marginalDist_nonneg (circuitBorn_nonneg L d U) _)
    (sampler_marginalDist_sum_one (circuitBorn_sum L d U) _)
    (q.law_nonneg _ _) (q.law_sum_one _ _)

/-- Trivial TV cap, including the small grids outside the coarse decomposition. -/
theorem retained_le_one (L d w : ℕ) {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    retainedError L d w γ ≤ 1 := by
  rw [retainedError_integral]
  refine (integral_mono (integrable_finset_sum _ fun S _ =>
    (integrable_tv_retained (univ \ S) w).const_mul _)
    (integrable_const (1 : ℝ)) (fun U =>
      rule_le_one L d w U (WindowRule.exactRule (circuitBorn_nonneg L d U)) hg hg')).trans_eq ?_
  simp

/-- The same cap applies to any finite bit budget, with no rounding penalty. -/
theorem rounded_le_one (L d w b : ℕ) {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    (∫ U, roundedTV L d w b γ U ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ 1 := by
  refine (integral_mono (roundedTV_integrable L d w b γ) (integrable_const (1 : ℝ))
    (fun U => rule_le_one L d w U (rule U (L * L + b) b) hg hg')).trans_eq ?_
  simp

end
end Paper.Seeded.BandSum
