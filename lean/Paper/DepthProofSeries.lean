import Paper.DepthProofWires
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic identities for the depth rescaling

These give the infinite wire sums and the derivative statements accompanying
the finite, derivative-free schedule estimate.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open Real Finset Paper.DepthNumbers
noncomputable section

theorem wire_series {r : ℝ} (hr : 0 ≤ r) (hu : r < 1)
    {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (ha' : ∀ m, a m ≤ 1)
    (hf : ∀ t, (∑ i ∈ range 4, a (t+i)) ≤ 2) :
    let α := 1-r
    Summable (fun m => a m * r^m) ∧
      (∑' m : ℕ, a m * r^m) ≤ (1+r)/(1-r^4) ∧
      (1+r)/(1-r^4) = 1/(α*(1+r^2)) ∧
      HasSum (fun m : ℕ => ((m:ℝ)+2) * r^m) ((1+α)/α^2) := by
  intro α
  have hα : 0 < 1-r := sub_pos.mpr hu
  have h₄ : 0 < 1-r^4 := sub_pos.mpr (pow_lt_one₀ hr hu (by decide))
  have he : (1+r)/(1-r^4) = 1/((1-r)*(1+r^2)) := by
    field_simp
    ring
  have hb := normal_sum hr hu ha ha' (fun t => by simpa only [mul_one] using hf t)
  have hs := summable_of_sum_range_le (fun m => mul_nonneg (ha m) (pow_nonneg hr m)) hb
  refine ⟨hs,(hs.tsum_le_of_sum_range_le hb).trans_eq he.symm,he,?_⟩
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hr]
  have ht := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).add
    (hasSum_geometric_of_lt_one hr hu)
  convert ht using 1
  · funext m
    rw [Nat.choose_one_right]
    push_cast
    ring
  · unfold α
    norm_num
    field_simp
    ring

theorem log_multiplier {θ : ℝ} (hθ : 867/1000 ≤ θ) :
    deriv (fun t => log (pairRatio t)) θ ≤ 2*(κ:ℝ)/(867/1000)^2 := by
  have ht : 0 < θ := by linarith
  have hk := kappa_pos
  have hp := pairRatio_pos ht
  have hd : HasDerivAt pairRatio ((1*(θ+2*(κ:ℝ))-θ*1)/(θ+2*(κ:ℝ))^2) θ :=
    (hasDerivAt_id' θ).div ((hasDerivAt_id' θ).add_const _) (by positivity)
  rw [(hd.log hp.ne').deriv]
  calc
    _ = 2*(κ:ℝ)/(θ*(θ+2*(κ:ℝ))) := by unfold pairRatio; field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      rw [sq]
      exact mul_le_mul hθ (by linarith) (by norm_num) ht.le


theorem envelope_deriv {A B x : ℝ} (ha : 0 ≤ A) (hab : A ≤ 9/10*B)
    (hx : 1 ≤ x) :
    deriv (fun u : ℝ => 1/10 + (u^A-1/10)*u^(-B)) x ≤ 0 := by
  have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hd := (((Real.hasDerivAt_rpow_const (p := A) (Or.inl hx'.ne')).sub_const (1/10)).mul
    (Real.hasDerivAt_rpow_const (p := -B) (Or.inl hx'.ne'))).const_add (1/10)
  rw [hd.deriv, rpow_sub hx',rpow_sub hx',rpow_one]
  have hp : 1 ≤ x^A := one_le_rpow hx ha
  have hf : A*x^A - (x^A-1/10)*B ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ B - A by linarith)
    linarith only [h,hab]
  apply le_trans _ (mul_nonpos_of_nonpos_of_nonneg hf
    (show 0 ≤ x^(-B)/x by positivity))
  exact le_of_eq (by ring)

theorem scheduled_envelope {τ : ℕ} (hτ : Admissible τ) :
    let f := fun x : ℝ => 1/10 + (x^(a₁ τ)-1/10)*x^(-(a₂ τ))
    f 1 = 1 ∧ ∀ x, 1 ≤ x → deriv f x ≤ 0 := by
  intro f
  have ha : a₁ τ < 9/10 * a₂ τ := by
    have he := (Rat.cast_lt (K := ℝ)).mpr hτ.power
    push_cast at he
    exact he
  have hk := kappa_pos
  refine ⟨by norm_num [f],fun x hx => envelope_deriv (by unfold a₁; positivity) ha.le hx⟩

theorem extra_pair_bound {x : ℝ} (hx : 1 ≤ x) (τ m : ℕ)
    (hm : (τ:ℝ) * (x-1) ≤ 2 * (m:ℝ)) :
    let θ := (lastTheta τ:ℝ)
    let r := pairRatio (θ+shift x)
    let E := exp (-(τ * (κ:ℝ) * (x-1) / (θ + 2*(κ:ℝ) + shift x)))
    r^m ≤ E ∧ E ≤ x^(-(a₂ τ)) := by
  intro θ r E
  have ht : 0 < θ := by unfold θ; linarith [(last_theta_range τ).1]
  have hk := kappa_pos
  have hs := shift_nonneg hx
  have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hts : 0 < θ + shift x := by positivity
  have hr : r ≤ exp (-(2*(κ:ℝ)/(θ+2*(κ:ℝ)+shift x))) := by
    apply le_trans _ (add_one_le_exp _)
    unfold r pairRatio
    rw [show θ+2*(κ:ℝ)+shift x = θ+shift x+2*(κ:ℝ) by ring]
    exact le_of_eq (by field_simp)
  constructor
  · apply (pow_le_pow_left₀ (pairRatio_pos hts).le hr m).trans
    unfold E
    rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hm hk.le]
  · have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx')
      (show 0 ≤ θ+2*(κ:ℝ) by positivity)
    have h₂ : log x * (θ + 2*(κ:ℝ) + shift x) ≤ (x-1) * (θ + 2*(κ:ℝ) + 1/5) := by
      unfold shift
      linarith only [h₁,log_squared hx]
    unfold E
    rw [rpow_def_of_pos hx', exp_le_exp, mul_neg, neg_le_neg_iff]
    unfold a₂
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity : 0 < θ + 2*(κ:ℝ) + 1/5) (by positivity)).mpr
    change log x * ((τ:ℝ)*(κ:ℝ)) * _ ≤ _ * (θ + 2*(κ:ℝ) + 1/5)
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (τ:ℝ)*(κ:ℝ) by positivity)]

end
end Paper.DepthProof
