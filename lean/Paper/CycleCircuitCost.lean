import Paper.CycleCircuit
import Paper.AdaptiveWindow

/-!
# Retained-output error and residual norms on a general schedule

All expectations use the actual product of one Haar measure per gate occurrence.
Measurability includes contexts in which the sampler uses its zero-denominator
convention. No assumption on the order of the matchings is needed here.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.Sampler Paper.MainTheorems
noncomputable section

def retainedTV (σ : ℕ → Fin 4) (L d w : ℕ) (γ : ℝ) (U : Gates σ L d) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S *
    tv (marginalDist (born σ L d U) (univ \ S)) (rowSampler (born σ L d U) (univ \ S) w)

def maskError (σ : ℕ → Fin 4) (L d w : ℕ) (S : Finset (Site L)) : ℝ :=
  ∫ U, tv (marginalDist (born σ L d U) (univ \ S))
    (rowSampler (born σ L d U) (univ \ S) w) ∂circuitHaar (Index σ L d)

def retainedError (σ : ℕ → Fin 4) (L d w : ℕ) (γ : ℝ) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S * maskError σ L d w S

def meanResidual (σ : ℕ → Fin 4) (L d : ℕ) (B C : Finset (Site L)) (i : Site L) : ℝ :=
  ∫ U, residualNorm (residualTable (born σ L d U) B C i) ∂circuitHaar (Index σ L d)

variable {σ : ℕ → Fin 4} {L d : ℕ}

theorem measurable_condFalseOn (B : Finset (Site L)) (i : Site L) (z : Site L → Bool) :
    Measurable (fun U => condFalseOn (born σ L d U) B i z) := by
  have hd : Measurable (fun U => marginalOn (born σ L d U) B z) :=
    Finset.measurable_sum _ fun x _ => (born_continuous σ L d x).measurable
  have hn : Measurable (fun U =>
      ∑ x ∈ univ.filter (fun x => agreeOn B z x ∧ x i = false), born σ L d U x) :=
    Finset.measurable_sum _ fun x _ => (born_continuous σ L d x).measurable
  exact Measurable.ite (measurableSet_eq_fun hd measurable_const) measurable_const (hn.div hd)

theorem measurable_rowSampler (T : Finset (Site L)) (w : ℕ) (z : ↥T → Bool) :
    Measurable (fun U => rowSampler (born σ L d U) T w z) := by
  unfold rowSampler
  refine Finset.measurable_prod T fun s _ => ?_
  have hcf := measurable_condFalseOn (σ := σ) (d := d) (retainedWindow T w s) s (pad T z)
  unfold condBitOn bit
  cases pad T z s
  · simpa using hcf
  · simpa using measurable_const.sub hcf

theorem tv_retained_le_one (T : Finset (Site L)) (w : ℕ) (U : Gates σ L d) :
    tv (marginalDist (born σ L d U) T) (rowSampler (born σ L d U) T w) ≤ 1 :=
  tv_le_one_of_prob
    (sampler_marginalDist_nonneg (born_nonneg σ L d U) T)
    (sampler_marginalDist_sum_one (born_sum σ L d U) T)
    (rowSampler_nonneg (born_nonneg σ L d U) T w)
    (rowSampler_sum_one (born_nonneg σ L d U) (born_sum σ L d U) T w)

theorem integrable_tv_retained (T : Finset (Site L)) (w : ℕ) :
    Integrable (fun U =>
      tv (marginalDist (born σ L d U) T) (rowSampler (born σ L d U) T w))
      (circuitHaar (Index σ L d)) := by
  have hm : Measurable (fun U =>
      tv (marginalDist (born σ L d U) T) (rowSampler (born σ L d U) T w)) := by
    unfold tv
    refine (Finset.measurable_sum _ fun z _ => ?_).div measurable_const
    have hp : Measurable fun U => marginalDist (born σ L d U) T z :=
      Finset.measurable_sum _ fun x _ => (born_continuous σ L d x).measurable
    exact continuous_abs.measurable.comp (hp.sub (measurable_rowSampler T w z))
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  have hnn : 0 ≤ tv (marginalDist (born σ L d U) T) (rowSampler (born σ L d U) T w) :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  rw [Real.norm_of_nonneg hnn]
  exact tv_retained_le_one T w U

theorem retainedTV_integrable (σ : ℕ → Fin 4) (L d w : ℕ) (γ : ℝ) :
    Integrable (retainedTV σ L d w γ) (circuitHaar (Index σ L d)) :=
  integrable_finset_sum _ fun S _ => (integrable_tv_retained (univ \ S) w).const_mul _

theorem retainedError_integral (σ : ℕ → Fin 4) (L d w : ℕ) (γ : ℝ) :
    retainedError σ L d w γ =
    ∫ U, retainedTV σ L d w γ U ∂circuitHaar (Index σ L d) := by
  unfold retainedTV
  rw [integral_finset_sum _ fun S _ => (integrable_tv_retained (univ \ S) w).const_mul _]
  exact sum_congr rfl fun S _ => (integral_const_mul _ _).symm

theorem maskError_nonneg (σ : ℕ → Fin 4) (L d w : ℕ) (S : Finset (Site L)) :
    0 ≤ maskError σ L d w S :=
  integral_nonneg fun _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem maskError_full (σ : ℕ → Fin 4) (L d : ℕ) (S : Finset (Site L)) :
    maskError σ L d L S = 0 := by
  have he (U : Gates σ L d) :=
    AdaptiveWindow.full_history le_rfl (born_nonneg σ L d U) (born_sum σ L d U) (univ \ S)
  simp [maskError, he, tv]

theorem retainedError_full (σ : ℕ → Fin 4) (L d : ℕ) (γ : ℝ) :
    retainedError σ L d L γ = 0 := by simp [retainedError, maskError_full]

theorem unit_bound (σ : ℕ → Fin 4) (L d w : ℕ) {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    retainedError σ L d w γ ≤ 1 := by
  have hw : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← Finset.powerset_univ]; exact mask_normalized γ
  refine le_trans (b := ∑ S : Finset (Site L), maskWeight γ S) ?_ hw.le
  refine sum_le_sum fun S _ => mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg hg _) (pow_nonneg (sub_nonneg.mpr hg') _)) ?_
  have h := integral_mono (integrable_tv_retained (σ := σ) (d := d) (univ \ S) w)
    (integrable_const 1) (fun U => tv_retained_le_one _ _ U)
  simpa [maskError] using h

theorem residualTable_statistic (B Y : Finset (Site L)) (i0 : Site L)
    (b : ↥B → Bool) (y : ↥Y → Bool) :
    Statistic (fun U => residualTable (born σ L d U) B Y i0 b y) := by
  have hcond_meas : Measurable (fun U => condSpinOn (born σ L d U) B i0 (pad B b)) :=
    (measurable_const.mul (measurable_condFalseOn B i0 (pad B b))).sub measurable_const
  refine ⟨?_, 2, fun U => ?_⟩
  · unfold residualTable
    refine Finset.measurable_sum _ fun x _ => ?_
    exact (measurable_const.sub hcond_meas).mul (born_continuous σ L d x).measurable
  · unfold residualTable
    have hcs_abs : |condSpinOn (born σ L d U) B i0 (pad B b)| ≤ 1 := by
      have ⟨h0, h1⟩ := condFalseOn_bounds (born_nonneg σ L d U) B i0 (pad B b)
      unfold condSpinOn; rw [abs_le]; constructor <;> linarith
    calc |∑ x ∈ univ.filter (fun z => agreeOn B (pad B b) z ∧ agreeOn Y (pad Y y) z),
            (signBit (x i0) - condSpinOn (born σ L d U) B i0 (pad B b)) * born σ L d U x|
        ≤ ∑ x ∈ univ.filter (fun z => agreeOn B (pad B b) z ∧ agreeOn Y (pad Y y) z),
            |(signBit (x i0) - condSpinOn (born σ L d U) B i0 (pad B b)) * born σ L d U x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ univ.filter (fun z => agreeOn B (pad B b) z ∧ agreeOn Y (pad Y y) z),
            2 * born σ L d U x := by
          apply sum_le_sum; intro x _
          rw [abs_mul, abs_of_nonneg (born_nonneg σ L d U x)]
          have hs : |signBit (x i0)| ≤ 1 := by cases x i0 <;> simp [signBit]
          have hsub : |signBit (x i0) - condSpinOn (born σ L d U) B i0 (pad B b)| ≤ 2 :=
            (abs_sub _ _).trans (by linarith)
          exact mul_le_mul_of_nonneg_right hsub (born_nonneg σ L d U x)
      _ ≤ ∑ x : Site L → Bool, 2 * born σ L d U x :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun x _ _ => mul_nonneg (by norm_num) (born_nonneg σ L d U x))
      _ = 2 := by rw [← Finset.mul_sum, born_sum σ L d U, mul_one]


theorem integrable_residualNorm (B C : Finset (Site L)) (i0 : Site L) :
    Integrable (fun U => residualNorm (residualTable (born σ L d U) B C i0))
      (circuitHaar (Index σ L d)) := by
  have hstat : Statistic (fun U => residualNorm (residualTable (born σ L d U) B C i0)) := by
    unfold residualNorm
    refine stat_sum fun b => stat_sum fun c => ?_
    have h := residualTable_statistic (σ := σ) (L := L) (d := d) B C i0 b c
    exact ⟨meas_abs h.meas, by simpa using h.bound⟩
  exact stat_int hstat

/-- Monotonicity of `meanResidual` under adding deletions (`E₁ ⊆ E₂ → meanResidual (Y \ E₂) ≤ meanResidual (Y \ E₁)`). -/
theorem meanResidual_mono_del (B Y : Finset (Site L)) (i0 : Site L)
    {E₁ E₂ : Finset (Site L)} (hsub : E₁ ⊆ E₂) :
    meanResidual σ L d B (Y \ E₂) i0 ≤ meanResidual σ L d B (Y \ E₁) i0 := by
  unfold meanResidual
  refine integral_mono (integrable_residualNorm B (Y \ E₂) i0)
    (integrable_residualNorm B (Y \ E₁) i0) fun U => ?_
  have h1 : residualTable (born σ L d U) B (Y \ E₁) i0 =
      sumOut E₁ (residualTable (born σ L d U) B Y i0) :=
    funext fun b => funext fun y => (sumOut_residualTable _ B Y E₁ i0 b y).symm
  have h2 : residualTable (born σ L d U) B (Y \ E₂) i0 =
      sumOut E₂ (residualTable (born σ L d U) B Y i0) :=
    funext fun b => funext fun y => (sumOut_residualTable _ B Y E₂ i0 b y).symm
  rw [h1, h2]
  exact residual_monotone hsub _

end
end Paper.CycleCircuit
