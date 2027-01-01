import Paper.ReviewWholeFamilies
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Complex.ExponentialBounds

/-! # SM S3, the exact long-component series and the two regimes -/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset Real FinalLayer
open scoped Classical
noncomputable section

variable {z : ℝ} {R n : ℕ}

theorem geometric (hz : 0 ≤ z) (hu : 64*z ≤ 1/2) (R : ℕ) :
    HasSum (fun s : ℕ => (64*z)^(R+s)) ((64*z)^R / (1-64*z)) ∧
    (64*z)^R / (1-64*z) ≤ 2 * (1/2:ℝ)^R := by
  have hx : 0 ≤ 64*z := by positivity
  have h := (hasSum_geometric_of_lt_one hx (by linarith)).mul_left ((64*z)^R)
  refine ⟨by simpa only [pow_add,div_eq_mul_inv] using h,?_⟩
  rw [div_le_iff₀ (by linarith)]
  exact (pow_le_pow_left₀ hx hu R).trans (by
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (1/2:ℝ)^R by positivity)])

theorem long_series (n R : ℕ) (hz : 0 ≤ z) (hu : 64*z ≤ 1/2) :
    partitionZ (grid n) (truth (largeEvent R)) z ≤
      exp ((n:ℝ)^2 * ((64*z)^R / (1-64*z))) - 1 := by
  let F := family (grid n) (truth (largeEvent R))
  let Q := fun C : Finset Point => R ≤ C.card
  let T := animals (grid n) Q
  have hn : ∅ ∉ F := fun h => by simpa using (large_support h).1
  have hh := family_mass (grid n) Q (fun _ _ h h' => le_trans h' (card_le_card h))
    (insert ∅ F) (by
      intro W hw
      rcases mem_insert.mp hw with rfl | h
      · simp [blanket]
      · exact ⟨mem_powerset.mp (mem_filter.mp h).1,(large_support h).2⟩) hz
  rw [sum_insert hn,card_empty,pow_zero,add_comm] at hh
  rw [le_sub_iff_add_le]
  refine hh.trans (exp_le_exp.mpr ?_)
  have hm : ∀ C ∈ T, C.card-R ∈ range ((grid n).card+1) := by
    intro C hc
    have h := card_le_card (animals_mem.mp hc).1
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun C => C.card-R) hm]
  have hg := (geometric hz hu R).1
  have h := hg.summable.sum_le_tsum (range ((grid n).card+1)) (fun _ _ => by positivity)
  rw [hg.tsum_eq] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  let L := T.filter fun C => C.card-R = s
  have ht (C : Finset Point) (hc : C ∈ L) :
      C ⊆ grid n ∧ island touch C ∧ C.card = R+s := by
    obtain ⟨h,k⟩ := mem_filter.mp hc
    obtain ⟨h',hi,hr⟩ := animals_mem.mp h
    unfold Q at hr
    exact ⟨h',hi,by omega⟩
  have hc := rooted_in (s := R+s) (grid n) L (by
    intro C hC
    obtain ⟨hC,hi,he⟩ := ht C hC
    obtain ⟨x,hx⟩ := hi.1
    exact ⟨hi,he,x,hC hx,hx⟩)
  have hc' : (L.card:ℝ) ≤ (n:ℝ)^2 * 64^(R+s) := by
    rw [show (grid n).card = n^2 by simp [grid,sq]] at hc
    exact_mod_cast hc
  rw [mul_pow,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc' (pow_nonneg hz _))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun C hC => le_of_eq (congrArg (z ^ ·) (ht C hC).2.2)

theorem exp_short {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : exp x - 1 ≤ 2*x := by
  have hc := convexOn_exp.2 (Set.mem_univ 1) (Set.mem_univ 0)
    hx (sub_nonneg.mpr hu) (by ring)
  simp only [smul_eq_mul,mul_one,mul_zero,add_zero,exp_zero] at hc
  linarith [mul_le_mul_of_nonneg_right exp_one_lt_d9.le hx]

theorem large_bound (hz : 0 ≤ z) (hu : 64*z ≤ 1/2)
    (h : 2*(n:ℝ)^2 * (1/2:ℝ)^R ≤ 1) :
    partitionZ (grid n) (truth (largeEvent R)) z ≤ 4*(n:ℝ)^2 * (1/2:ℝ)^R := by
  have ht := mul_le_mul_of_nonneg_left (geometric hz hu R).2 (sq_nonneg (n:ℝ))
  rw [mul_left_comm,← mul_assoc] at ht
  refine (long_series n R hz hu).trans ((sub_le_sub (exp_le_exp.mpr ht) le_rfl).trans ?_)
  exact (exp_short (by positivity) h).trans_eq (by ring)

end
end Paper.ReviewWhole
