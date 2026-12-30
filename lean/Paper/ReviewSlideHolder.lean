import Paper.ReviewSlideCounting
import Mathlib.Analysis.MeanInequalities

/-!
# Hölder interpolation of the descendant masses with the exact logarithmic cost
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

theorem interpolate {ι : Type*} (s : Finset ι) (a u : ι → ℝ)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    (∑ i ∈ s, a i * exp (α * u i)) ≤
      (∑ i ∈ s, a i)^(1-α) * (∑ i ∈ s, a i * exp (u i))^α ∧
    (∑ i ∈ s, a i)^(1-α) * (∑ i ∈ s, a i * exp (u i))^α ≤
      (∑ i ∈ s, a i)^(1-α) * (∑ i ∈ s, exp (u i))^α := by
  have hb : 0 < 1-α := by linarith
  have hc : HolderConjugate (1-α)⁻¹ α⁻¹ :=
    ⟨by rw [inv_inv,inv_inv,inv_one,sub_add_cancel],inv_pos.mpr hb,inv_pos.mpr hα⟩
  let f : ι → ℝ := fun i => (a i)^(1-α)
  let g : ι → ℝ := fun i => (a i * exp (u i))^α
  have hf (i) (hi : i ∈ s) : 0 ≤ f i := rpow_nonneg (ha i hi).1 _
  have hg (i) (hi : i ∈ s) : 0 ≤ g i :=
    rpow_nonneg (mul_nonneg (ha i hi).1 (exp_pos _).le) _
  have h₁ : ∑ i ∈ s, (f i)^((1-α)⁻¹) = ∑ i ∈ s, a i := by
    exact sum_congr rfl fun i hi => rpow_rpow_inv (ha i hi).1 hb.ne'
  have h₂ : ∑ i ∈ s, (g i)^(α⁻¹) = ∑ i ∈ s, a i * exp (u i) := by
    exact sum_congr rfl fun i hi => rpow_rpow_inv (mul_nonneg (ha i hi).1 (exp_pos _).le) hα.ne'
  have he : ∑ i ∈ s, f i * g i = ∑ i ∈ s, a i * exp (α * u i) := by
    refine sum_congr rfl fun i hi => ?_
    dsimp only [f,g]
    rw [mul_rpow (ha i hi).1 (exp_pos _).le,← mul_assoc,
      ← rpow_add_of_nonneg (ha i hi).1 hb.le hα.le,sub_add_cancel,rpow_one,← exp_mul,mul_comm (u i)]
  have h := inner_le_Lp_mul_Lq_of_nonneg s hc hf hg
  rw [he,h₁,h₂,one_div,one_div,inv_inv,inv_inv] at h
  refine ⟨h,mul_le_mul_of_nonneg_left (rpow_le_rpow ?_ ?_ hα.le)
    (rpow_nonneg (sum_nonneg fun i hi => (ha i hi).1) _)⟩
  · exact sum_nonneg fun i hi => mul_nonneg (ha i hi).1 (exp_pos _).le
  exact sum_le_sum fun i hi => mul_le_of_le_one_left (exp_pos _).le (ha i hi).2

theorem explicit_round {V : Labels} {μ : SwapLaw} (h : Generated V μ)
    (r : StrictRound V) {α t : ℝ} (hα : 0 < α) (hα' : α < 1)
    (scale : α*t = log (5/4)/4) :
    strictExtendLaw r μ (fun _ => 1) ≤
      (4/3:ℝ)^r.xs.length * ((μ (fun _ => 1))^(1-α) *
      ((2:ℝ)^r.roots.card * (1+exp (-t))^r.E.card)^α) := by
  obtain ⟨a,hp,ha,hpur⟩ := generated_purity h
  have hcap := coefficient_cap V.powerset a
    (fun A Y => (1/2:ℝ)^((A \ Y) ∪ (Y \ A)).card)
    hp (fun _ _ _ _ => by positivity) (by intro Y _; simp) hpur
  let u (A : Labels) := -t * (badEdges r.E A).card
  have hi := interpolate V.powerset a u hα hα' hcap
  have hm : μ (fun _ => 1) = ∑ A ∈ V.powerset, a A := by simp only [ha,mul_one]
  rw [hm,strictExtendLaw,ha]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((hi.1.trans hi.2).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (sum_nonneg fun _ _ => (exp_pos _).le) (binomial r.span t) hα.le)
      (rpow_nonneg (sum_nonneg hp) _))) (by positivity : 0 ≤ (4/3:ℝ)^r.xs.length))
  rw [mul_sum]
  apply sum_le_sum
  intro A hA
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hp A hA)
  have hc := descendants r A
  rw [←scale,neg_mul,←mul_neg,mul_assoc,mul_neg t,←neg_mul t] at hc
  exact hc

theorem explicit_log {V : Labels} {μ : SwapLaw} (h : Generated V μ)
    (r : StrictRound V) {α t : ℝ} (hα : 0 < α) (hα' : α < 1)
    (scale : α*t = log (5/4)/4)
    (hpos : 0 < μ (fun _ => 1)) (hnext : 0 < strictExtendLaw r μ (fun _ => 1)) :
    log (strictExtendLaw r μ (fun _ => 1)) ≤
      (1-α)*log (μ (fun _ => 1)) + r.xs.length*log (4/3) +
        α*(r.roots.card*log 2 + r.E.card*log (1+exp (-t))) := by
  have hle := log_le_log hnext (explicit_round h r hα hα' scale)
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_rpow hpos,log_rpow (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at hle
  linarith

end
end Paper.ReviewSlide
