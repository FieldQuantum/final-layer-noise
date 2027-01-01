import Paper.ReviewS8squareCyclicMidpoint
import Paper.ReviewS8squareCyclicAverage
import Paper.ReviewSlideCyclicLocal

/-!
# Original size rule and sharp suppression from the exact history count
-/

set_option autoImplicit false
namespace Paper.ReviewS8squareCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section


open Paper.SpecialUnitary
variable {σ : ℕ → Fin 4} {L d K r : ℕ}

/-- At the original qualitative threshold the fourth-root rule automatically
meets the size inequality used by the two-colour argument. -/
theorem quarter_sized (hd : threshold ≤ d) : 9 * (K_of_d d)^2 ≤ d := by
  have hpos : 1 ≤ d := le_trans (by decide) (depth_large hd)
  have hd' : (6:ℕ)^4 < d := by
    have hlarge := log_large hd
    have hle := log_le_sub_one_of_pos (by positivity : 0 < (d:ℝ))
    have h : (6:ℝ)^4 < d := by linarith
    exact_mod_cast h
  have hk := K_of_d_gt_of_pow4_lt hd'
  have h₁ : K_of_d d ≤ 2 * (K_of_d d - 1) := by omega
  have h₂ : 6^2 ≤ (K_of_d d - 1)^2 := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ 9 * (2 * (K_of_d d - 1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
    _ = 6^2 * (K_of_d d - 1)^2 := by ring
    _ ≤ (K_of_d d - 1)^2 * (K_of_d d - 1)^2 := Nat.mul_le_mul_right _ h₂
    _ = (K_of_d d - 1)^4 := by ring
    _ ≤ d := (K_of_d_pred_lt hpos).le

/-- The logarithmic estimate obtained by using the sharp midpoint recurrence
and then counting the changes of each successful record. -/
theorem sharp_amplitude (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (h : Regime L d K) (B : Box L d K) :
    B.scheduledAmplitude σ ≤ boxCost B := by
  let U := B.scheduledSupport σ
  let Z := B.scheduledMidpoint σ U
  let J := (B.scheduledJ σ).card
  have hz : 0 < Z := B.scheduledMidpoint_pos σ U
  obtain ⟨ha,hb⟩ := B.scheduledMidpoint_estimate hσ h hd U (B.scheduledSupport_region σ h)
  have hmid : log Z ≤ 280000*(1+B.b*d*log (d:ℝ)) := ha.trans hb
  have hidle : J ≤ 1060*B.b*d := B.scheduledJ_le hσ h
  have hw : B.scheduledRestricted σ U ≤ Z * (4/5:ℝ)^((1/512:ℝ)*d*B.k) :=
    B.history_mass hσ h U (B.scheduledSupport_sub σ)
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [ReviewSlideCyclic.amplitude_sq]
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (2:ℝ)^J)).trans ?_
  have hpow : (2:ℝ)^J = exp ((J:ℝ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [hpow,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4/5),
    show (4:ℝ)/5 = (5/4)⁻¹ by norm_num,log_inv,←exp_log hz,←exp_add,←exp_add,
    sq,←exp_add,exp_le_exp]
  have hj : (J:ℝ)*log 2 ≤ 1060*B.b*d :=
    (mul_le_of_le_one_right (by positivity)
      (show log 2 ≤ 1 from by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans
      (by exact_mod_cast hidle)
  have hl : 1 ≤ log (d:ℝ) := by linarith [log_large hd]
  have hbd := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (B.b:ℝ)*d)
  have hk := mul_le_mul_of_nonneg_right CycleCircuit.Local.log_lower (by positivity : 0 ≤ (d:ℝ)*B.k)
  linarith [show 0 ≤ (B.b:ℝ)*d by positivity, show 0 ≤ (d:ℝ)*B.k by positivity]


end
end Paper.ReviewS8squareCyclic
