import Paper.RouteStatisticsMeasure
import Paper.RouteStatisticsDesign

/-!
# SM S10. Haar-compatible circuit and record sampling

This integrates finite, circuit-dependent record batches against a
general circuit probability measure. The variance split is expressed
under one integral so the square of the reported standard error and
the square of the error of the mean have the same expectation.
-/

set_option autoImplicit false
namespace Paper.RouteStatistics
open Finset MeasureTheory Paper.CircuitDisintegration Paper.ObservableMean
open Paper.Empirical Paper.Empirical.Sharing
noncomputable section

variable {Ω Z : Type} [MeasurableSpace Ω] [Fintype Z] {C : ℕ}

def Reports (μ : Measure Ω) (K f : Ω → Z → ℝ) (C : ℕ) (m v : Ω → ℝ) : Prop :=
  letI : MeasurableSpace Z := ⊤
  let ν := independent (kernelMeasure μ K) C
  let stat := fun z : Ω × Z => f z.1 z.2
  let t := ∫ u, m u ∂μ
  let e := (∫ u, v u + (m u - t)^2 ∂μ) / C
  IsProbabilityMeasure ν ∧
  (∫ zs, empirical stat zs ∂ν) = t ∧
  (∫ zs, (empirical stat zs - t)^2 ∂ν) = e ∧
  (∫ zs, circuitSE stat zs ^ 2 ∂ν) = e

theorem kernel_se (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K f : Ω → Z → ℝ} {m v : Ω → ℝ}
    (hk : ∀ z, Measurable (fun u => K u z))
    (hn : ∀ u z, 0 ≤ K u z) (hs : ∀ u, ∑ z, K u z = 1)
    (hf : ∀ z, Measurable (fun u => f u z)) (hb : ∀ u z, |f u z| ≤ 1)
    (hm : ∀ u, mean (K u) (f u) = m u) (hv : ∀ u, variance (K u) (f u) = v u)
    (hc : 1 < C) : Reports μ K f C m v := by
  letI : MeasurableSpace Z := ⊤
  letI : DiscreteMeasurableSpace Z := ⟨fun _ => trivial⟩
  let stat := fun z : Ω × Z => f z.1 z.2
  let t := ∫ u, m u ∂μ
  haveI : IsProbabilityMeasure (kernelMeasure μ K) :=
    isProbabilityMeasure_kernelMeasure μ K hk hn hs
  have he : (∫ z, stat z ∂kernelMeasure μ K) = t := by
    rw [integral_kernelMeasure μ K hk hn hs hf hb]
    exact integral_congr_ae (Filter.Eventually.of_forall hm)
  have h₂ : (∫ z, (stat z - t)^2 ∂kernelMeasure μ K) =
      ∫ u, v u + (m u - t)^2 ∂μ := by
    have hme (z : Z) : Measurable (fun u => (stat (u,z) - t)^2) :=
      ((hf z).sub_const _).pow_const _
    have hbd (u : Ω) (z : Z) : |(stat (u,z) - t)^2| ≤ (1+|t|)^2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_right (hb u z) _)) _
    rw [integral_kernelMeasure μ K hk hn hs hme hbd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change mean (K u) (fun z => (f u z - t)^2) = v u + (m u - t)^2
    rw [shifted (hs u) (f u) t, hm, hv]
  have hj := iid_measure (kernelMeasure μ K) (f := stat)
    (measurable_prod_finite_right hf) (fun z => hb z.1 z.2) hc
  dsimp only at hj
  rw [he, h₂] at hj
  exact ⟨by unfold independent; infer_instance, hj⟩

end
end Paper.RouteStatistics
