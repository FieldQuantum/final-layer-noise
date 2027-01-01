import Paper.RoutePriorConditioning
import Paper.RoutePriorSphere

/-!
# S4. Uniform rate and its downward closure

One compactness constant works for every smaller rate, including zero.
The average is taken under the physical Haar law and the uniform site law.
-/
set_option autoImplicit false
namespace Paper.NewSingle
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.SphereAxis Paper.HaarMeasure Paper.SpecialUnitary
open Paper.Sampler Paper.ReviewMaskavg Paper.RoutePrior
open Paper.DepthGeometry (Cyclic)
noncomputable section

theorem rate_mono {M : ℕ} {r η t : ℝ} (hu : CompactRate M r η) (ht : 0 ≤ t) (hle : t ≤ η) :
    CompactRate M r t := by
  intro k hk hmk g hg
  have hb := (functionals hg hk).2
  have hu' := hu k hk hmk g hg
  rw [div_mul_eq_mul_div, mul_div_assoc] at hu'
  rw [div_mul_eq_mul_div, mul_div_assoc]
  rcases le_total (full haarU2 g / r) (normMean haarU2 g) with h|h
  · nlinarith only [hu', mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr h)]
  · nlinarith only [hb, mul_nonneg ht (sub_nonneg.mpr h)]

theorem smaller_rate {M : ℕ} {r : ℝ} (hM : 0 < M) (hr : 0 < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ η →
    ∀ {σ : ℕ → Fin 4} {L d : ℕ},
    Cyclic σ → 2 ≤ L → 4 ≤ d → ∀ (W : Site L → Gate Qubit)
      (B Y V E : Finset (Site L)) (i : Site L), Disjoint B Y → i ∉ Y →
    V ⊆ Y → E ⊆ Y \ V → 0 < V.card → V.card ≤ M →
    let ν := productHaar (Index σ L d)
    let g := fun U A => residualNorm (sumOut A (residualTable (measurement σ L d W U) B Y i))
    let one := fun U => (∑ v ∈ V, g U (insert v E)) / (V.card:ℝ)
    Integrable one ν ∧
      (∫ U, one U ∂ν) ≤ (1-t)*(∫ U, g U E ∂ν) + t/r*(∫ U, g U (E ∪ V) ∂ν) := by
  obtain ⟨η,hη,hη',hu⟩ := sphere_rate hM hr hr'
  refine ⟨η,hη,hη',?_⟩
  intro t ht hle σ L d hσ hL hd W B Y V E i hBY hi hV hE hpos hcard ν g one
  have hf := fun A => integral_F hσ hL hd W hBY i A
  have hs : V ⊆ Y \ E := fun v hv =>
    mem_sdiff.mpr ⟨hV hv,fun he => (mem_sdiff.mp (hE he)).2 hv⟩
  refine ⟨(integrable_finset_sum _ (fun v _ => (hf (insert v E)).1)).div_const _,?_⟩
  unfold one g
  rw [integral_div, integral_finset_sum _ (fun v _ => (hf (insert v E)).1)]
  change (∑ v ∈ V, F σ d W B Y i (insert v E)) / (V.card:ℝ) ≤
    (1-t)*F σ d W B Y i E + t/r*F σ d W B Y i (E ∪ V)
  simp_rw [fun A => (hf A).2]
  exact compact_prior_loss (rate_mono hu ht hle) hσ hL hd hBY hi hs hpos hcard

end
end Paper.NewSingle
