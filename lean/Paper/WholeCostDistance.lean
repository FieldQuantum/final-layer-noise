import Paper.WholeCostShell
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summing the two tails of the whole-block estimate in SM S4

The distance shell count gives the article's bound with a closed form
for the infinite series. A quadratic-exponential estimate bounds the
number of reveals before the reserved blocks, without a window condition.
-/
set_option autoImplicit false
namespace Paper.WholeCost

open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure

noncomputable section
variable {L d w k : ℕ}

theorem distance_series (hd : 1 ≤ d) :
    HasSum (fun r : ℕ => (r:ℝ)*exp (-rate d*r))
      (exp (-rate d) / (1-exp (-rate d))^2) := by
  have hr : ‖exp (-rate d)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]
    exact neg_neg_of_pos (rate_pos hd)
  convert hasSum_coe_mul_geometric_of_norm_lt_one hr using 1
  funext r
  rw [mul_comm (-rate d),exp_nat_mul]

theorem weighted_shells (hd : 1 ≤ d) (i : Site L) (S : Finset (Site L))
    (hS : ∀ j ∈ S, 0 < radius i j) :
    ∑ j ∈ S, exp (-rate d * radius i j) ≤
      8 * (exp (-rate d) / (1-exp (-rate d))^2) := by
  let R := S.image (radius i)
  have hm (j : Site L) (hj : j ∈ S) : radius i j ∈ R := mem_image_of_mem _ hj
  rw [← sum_fiberwise_of_maps_to (g := radius i) hm]
  have hs := distance_series hd
  have hb := hs.summable.sum_le_tsum R (fun _ _ => by positivity)
  rw [hs.tsum_eq] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num))
  rw [Finset.mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr' : 0 < r := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    exact hS j hj
  rw [sum_congr rfl (show ∀ j ∈ S.filter (fun j => radius i j = r),
    exp (-rate d*radius i j) = exp (-rate d*r) from fun _ h => by rw [(mem_filter.mp h).2]),
    sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast shell_card i S hr') (exp_pos _).le

theorem distance_factor (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {i j : Site L} (hw : w < radius i j) :
    exp (-(blockRadius d i j:ℝ)) ≤
      exp 1 * exp (-rate d*w) * exp (-rate d*radius i j) := by
  have hs : 0 < (side d:ℝ) := by exact_mod_cast side_pos hd
  have h₁ : (radius i j:ℝ) ≤ side d * ((blockRadius d i j:ℝ)+1) := by
    exact_mod_cast radius_le hd hN i j
  have h₂ : 2 * rate d * radius i j ≤ (blockRadius d i j:ℝ)+1 := by
    rw [rate, ← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h₁]
  have h₃ := mul_le_mul_of_nonneg_left (show (w:ℝ) ≤ radius i j by exact_mod_cast hw.le)
    (rate_pos hd).le
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [h₂,h₃]

/-- The closed-form distance contribution at the concrete rate c₀ = 1. -/
theorem distance_tail (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (i : Site L) (S : Finset (Site L)) (hw : ∀ j ∈ S, w < radius i j) :
    ∑ j ∈ S, exp (-(blockRadius d i j:ℝ)) ≤
      8 * exp 1 * exp (-rate d*w) * (exp (-rate d) / (1-exp (-rate d))^2) := by
  refine (sum_le_sum (fun j hj => distance_factor hd hN (hw j hj))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (weighted_shells hd i S
    (fun j hj => (Nat.zero_le _).trans_lt (hw j hj))) (by positivity)).trans_eq (by ring)

/-- An explicit bound on the supremum L² exp(−L/(6D)). -/
theorem quadratic_tail {x D : ℝ} (hx : 0 ≤ x) (hD : 0 < D) :
    x^2 * exp (-x/(6*D)) ≤ (12*D)^2 := by
  have h : x ≤ exp (x/(12*D))*(12*D) := by
    rw [← div_le_iff₀ (by positivity)]
    linarith only [add_one_le_exp (x/(12*D))]
  have hs := pow_le_pow_left₀ hx h 2
  rw [mul_pow,sq (exp _), ← exp_add] at hs
  rw [neg_div,exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have ht : x/(12*D)+x/(12*D) = x/(6*D) := by field_simp; ring
  rwa [ht,mul_comm (exp _)] at hs

theorem reserve_tail (hd : 1 ≤ d) (hk : k < N_of_Ld L d)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L) :
    sites L * discount ^ (outsideRows L d w k).card ≤ (12*(side d:ℝ))^2 := by
  have hD : 0 < (side d:ℝ) := by exact_mod_cast side_pos hd
  have hl : (L:ℝ) ≤ 2*side d*(outsideRows L d w k).card := by
    exact_mod_cast complete_rows_lower hd hk hw hbig
  rw [sites,Nat.cast_pow,discount_pow]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    (quadratic_tail (Nat.cast_nonneg L) hD)
  rw [exp_le_exp,le_div_iff₀ (by positivity)]
  linarith only [hl]

end
end Paper.WholeCost
