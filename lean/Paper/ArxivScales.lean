import Paper.ReviewWholeConstants
import Mathlib.Data.Complex.ExponentialBounds

/-!
# SM S3, the pattern count at the two block widths

At the fourth-root width, the entropy divided by depth vanishes (SM 1112,
1249). For the enlarged width in SM 1474–1496, the ratio of the squared
width to depth tends to δ². The hypothesis on δ controls the entropy even
in this regime. All bounds are independent of the lattice and the circuit.
-/

set_option autoImplicit false
namespace Paper.ArxivJoint
open Real Filter Topology Asymptotics
open Paper.CoarseGrid (K_of_d)
open Paper.CycleCircuit.Local (threshold)
open Paper.CycleCircuit.Exposed (records_scale)
open Paper.ReviewWhole.Variable (Width width eventually_width)
noncomputable section

private theorem log_eight_eq : log 8 = 3 * log 2 := by
  rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
  norm_num

private theorem log_eight_upper : log 8 ≤ 21/10 := by
  rw [log_eight_eq]
  linarith only [Real.log_two_lt_d9]

/-- The same concrete depth threshold as the local estimate suffices. -/
theorem fourth_entropy {d : ℕ} (hd : threshold ≤ d) :
    9*(K_of_d d:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100 := by
  have h : 100000000 * (K_of_d d:ℝ)^2 ≤ d := by exact_mod_cast records_scale hd
  have hK := sq_nonneg (K_of_d d:ℝ)
  linarith only [h, hK, mul_le_mul_of_nonneg_left log_eight_upper hK]

/-- A fixed choice satisfying the enlarged-width hypothesis. -/
theorem admissible_delta :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/3 ∧ 9*δ^2*log 8 ≤ (1/46080:ℝ)/100 := by
  refine ⟨1/10000, by norm_num, by norm_num, ?_⟩
  linarith only [log_eight_upper]

/-- The pattern entropy requirement implies the older width condition.
Rounding down preserves the new entropy bound pointwise. -/
theorem enlarged_width {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/3)
    (hc : 9*δ^2*log 8 ≤ (1/46080:ℝ)/100) :
    ∀ᶠ d : ℕ in atTop, Width d (width δ d) ∧
      9*(width δ d:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100 := by
  have hprev : 3*δ^2*log 2 ≤ 1/184320 := by
    rw [log_eight_eq] at hc
    linarith only [hc]
  obtain ⟨d₀, hd₀⟩ := eventually_width hδ hu hprev
  filter_upwards [eventually_ge_atTop d₀] with d hd
  refine ⟨(hd₀ d hd).1, ?_⟩
  have hu' : (width δ d:ℝ) ≤ δ * √(d:ℝ) := Nat.floor_le (by positivity)
  have hs := pow_le_pow_left₀ (by positivity) hu' 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hs
  linarith only [mul_le_mul_of_nonneg_right hs (log_nonneg (by norm_num : (1:ℝ) ≤ 8)),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) d)]

private theorem sqrt_depth : Tendsto (fun d : ℕ => √(d:ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b^2))]
    with d hd
  exact Real.le_sqrt_of_sq_le hd

/-- The actual ratio tends to zero for K = ⌈d^(1/4)⌉. -/
theorem fourth_tendsto :
    Tendsto (fun d : ℕ => (K_of_d d:ℝ)^2 / d) atTop (𝓝 0) := by
  have hu : Tendsto (fun d : ℕ => 4 / √(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sqrt_depth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_ge_atTop threshold] with d hd
    have hp := CycleCircuit.Local.depth_large hd
    have hr : 0 < (d:ℝ) := by positivity
    rw [div_le_div_iff₀ hr (by positivity)]
    have h := mul_le_mul_of_nonneg_right (ReviewWhole.quarter_width hd) (Real.sqrt_nonneg (d:ℝ))
    rwa [mul_assoc, ← sq, Real.sq_sqrt hr.le] at h

theorem fourth_little_o :
    (fun d : ℕ => (K_of_d d:ℝ)^2) =o[atTop] (fun d : ℕ => (d:ℝ)) := by
  refine isLittleO_of_tendsto' ?_ fourth_tendsto
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  exact fun h => ((Nat.cast_pos.mpr hd : (0:ℝ) < d).ne' h).elim

/-- At enlarged width the ratio has a nonzero limit for every δ > 0. -/
theorem enlarged_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun d : ℕ => (width δ d:ℝ)^2 / d) atTop (𝓝 (δ^2)) := by
  have h := ((tendsto_nat_floor_mul_div_atTop hδ.le).comp sqrt_depth).pow 2
  simpa only [Function.comp_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), width] using h

end
end Paper.ArxivJoint
