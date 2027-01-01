import Paper.ShallowUniformScale
import Paper.OperationalUniformReciprocal
import Paper.AllToAllLimit

/-!
# Main 401. Two logarithmic depths at the same vanishing rate

Take n = 2(m+1) and γ = log(n)/n. The number nγ tends to infinity.
The mean TV error of independent fair bits tends to one at coefficient 1/10
and to zero at coefficient 200. Both depths are rounded up to integers.
-/
set_option autoImplicit false

namespace Paper.ShallowUniform
open Filter Topology Real Paper.OperationalUniform
noncomputable section

theorem rate_eq (n : ℕ) : (rate n : ℝ) = log n / n := rfl

theorem rate_vanishes : Tendsto (fun m => (rate (evenSize m) : ℝ)) atTop (𝓝 0) :=
  SquareFar.log_over_n.comp evenSize_tendsto

theorem budget_diverges :
    Tendsto (fun m => (evenSize m : ℝ) * (rate (evenSize m) : ℝ)) atTop atTop := by
  simp_rw [budget]
  exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp evenSize_tendsto)

/-- Rounding contributes at most one divided by the natural logarithm. -/
theorem coefficient_limit {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun m => (logDepth b (evenSize m) : ℝ) / log (evenSize m)) atTop (𝓝 b) := by
  have hl : Tendsto (fun m => log (evenSize m)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp evenSize_tendsto)
  have hu : Tendsto (fun m => b + (log (evenSize m))⁻¹) atTop (𝓝 b) := by
    simpa only [add_zero] using hl.inv_tendsto_atTop.const_add b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hl.eventually (eventually_gt_atTop 0)] with m hm
    exact (le_div_iff₀ hm).mpr (logDepth_bounds hb _).1
  · filter_upwards [hl.eventually (eventually_gt_atTop 0)] with m hm
    rw [div_le_iff₀ hm,add_mul,inv_mul_cancel₀ hm.ne']
    exact (logDepth_bounds hb _).2.le

theorem shallow_limit :
    Tendsto (fun m => completeError (evenSize m) (logDepth (1/10) (evenSize m))
      (rate (evenSize m))) atTop (𝓝 1) := by
  have hs : Tendsto (fun m => √(evenSize m:ℝ)) atTop atTop := by
    simp_rw [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      (tendsto_natCast_atTop_atTop.comp evenSize_tendsto)
  have he : Tendsto (fun m => exp (-(√(evenSize m:ℝ)/640))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hs.atTop_div_const (by norm_num : (0:ℝ) < 640)))
  have hl : Tendsto (fun m => 1 - exp (-(√(evenSize m:ℝ)/640))) atTop (𝓝 1) := by
    simpa only [sub_zero] using he.const_sub 1
  have hb := (rate_vanishes.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)).mono
    (fun m hm => shallow_bounds (evenSize_admissible m).1
      (le_trans (by decide) (evenSize_admissible m).2) hm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem deep_limit :
    Tendsto (fun m => completeError (evenSize m) (logDepth 200 (evenSize m))
      (rate (evenSize m))) atTop (𝓝 0) := by
  simp_rw [completeError_eq]
  exact AllToAll.mean_tv_tendsto_zero (γ := fun m => (rate (evenSize m) : ℝ))
    (fun m => (rate _).property.1) (fun m => (rate _).property.2)
    evenSize_tendsto (Eventually.of_forall fun m => (evenSize_admissible m).1)
    (Eventually.of_forall fun m => (logDepth_bounds (by norm_num : (0:ℝ) ≤ 200) _).1)
    budget_diverges

/-- With the same physical rate at both depths, even a diverging number
of expected flags does not make every positive logarithmic coefficient
sufficient. The TV distance is evaluated before the circuit average. -/
theorem coefficient_counterexample :
    let n := fun m : ℕ => 2*(m+1)
    let r := fun m => rate (n m)
    let D := fun (b : ℝ) m => ⌈b * log (n m)⌉₊
    let err := fun (b : ℝ) m => AllToAll.expectation (D b m)
      (AllToAll.noisyError (V := Fin (n m)) (r m).property.1 (r m).property.2)
    (∀ m, (r m : ℝ) = log (n m) / n m) ∧
    Tendsto (fun m => (r m : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun m => (n m : ℝ)*(r m : ℝ)) atTop atTop ∧
    Tendsto (fun m => (D (1/10) m : ℝ) / log (n m)) atTop (𝓝 (1/10)) ∧
    Tendsto (fun m => (D 200 m : ℝ) / log (n m)) atTop (𝓝 200) ∧
    Tendsto (err (1/10)) atTop (𝓝 1) ∧
    ¬ Tendsto (err (1/10)) atTop (𝓝 0) ∧
    Tendsto (err 200) atTop (𝓝 0) := by
  have hs := shallow_limit
  have hd := deep_limit
  simp_rw [completeError_eq] at hs hd
  exact ⟨fun _ => rfl, rate_vanishes, budget_diverges, coefficient_limit (by norm_num),
    coefficient_limit (by norm_num), hs, fun hz => one_ne_zero (tendsto_nhds_unique hs hz), hd⟩

end
end Paper.ShallowUniform
