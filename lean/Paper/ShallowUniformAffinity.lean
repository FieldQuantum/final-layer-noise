import Paper.AllToAll
import Paper.SquareFarAffinity

/-!
# Small logarithmic depths. A one-site second moment forces an affinity deficit
-/

set_option autoImplicit false

namespace Paper.ShallowUniform
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.AllToAll Paper.SpecialUnitary
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
open Paper.SquareFar
open scoped Paper.SquareFar
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ} {γ : ℝ}

/-- The deficit is at least one eighth of the squared binary bias. -/
theorem affinity_deficit {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    affinity p ≤ 1 - (2*p - 1)^2/8 := by
  have he := affinity_sq hp hp'
  have hr := Real.sq_sqrt (mul_nonneg hp (sub_nonneg.mpr hp'))
  nlinarith [sq_nonneg (1 - affinity p),sq_nonneg (1/2 - Real.sqrt (p * (1-p)))]

def overlap (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (i : V) (ψ : State V) : ℝ :=
  affinity (single (noisyBorn (depolarizingChannel γ h0 h1) ψ) i false)

theorem continuous_overlap (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (i : V) :
    Continuous (overlap h0 h1 i) := by
  unfold overlap
  apply continuous_affinity.comp
  simp_rw [noisyBorn_depolarizing]
  unfold single depol push bornProb
  exact continuous_finset_sum _ fun _ _ =>
    (continuous_finset_sum _ fun x _ =>
      (((continuous_apply (configBoolEquiv V x)).norm).pow 2).mul continuous_const).mul continuous_const

/-- The Walsh coefficient is taken before readout. Readout shrinks
the binary bias by exactly 1−γ. -/
theorem pointwise (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (i : V) (ψ : State V)
    (hn : normSqState ψ = 1) :
    overlap h0 h1 i ψ ≤ 1 - (1-γ)^2/8 * walsh (bornProb ψ) {i} ^ 2 := by
  rw [overlap,noisyBorn_depolarizing]
  let p := depol γ (bornProb ψ)
  have hs := bornProb_sum ψ hn
  have hh := single_sum (depol_sum γ hs) i
  rw [Fintype.sum_bool] at hh
  have hp (b : Bool) : 0 ≤ single p i b :=
    single_nonneg (depol_nonneg h0 h1 (bornProb_nonneg ψ)) i b
  have hu : single p i false ≤ 1 := by
    change single p i true + single p i false = 1 at hh
    linarith [hp true]
  have hb : 2 * single p i false - 1 = (1-γ) * walsh (bornProb ψ) {i} := by
    have h := single_walsh hs i false
    simp [signBit] at h
    rw [show p = depol γ (bornProb ψ) from rfl,single_depol hs]
    nlinarith
  refine (affinity_deficit (hp false) hu).trans_eq ?_
  rw [hb]
  ring

/-- Any lower bound on the ideal second moment passes through the
one-site estimate under the actual product Haar measure of a schedule. -/
theorem mean_overlap_site (σ : Schedule V d) (i : V) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hm : (1/5:ℝ)^d ≤ ∫ U, walsh (bornProb (state (edges σ) (embed U))) {i} ^ 2
      ∂productHaar (Fin (edges σ).length)) :
    (∫ U, overlap h0 h1 i (state (edges σ) (embed U)) ∂productHaar (Fin (edges σ).length)) ≤
      1 - (1-γ)^2/8 * (1/5:ℝ)^d := by
  let μ := productHaar (Fin (edges σ).length)
  let F := fun U => walsh (bornProb (state (edges σ) (embed U))) {i} ^ 2
  have hi : Integrable F μ := expectation_integrable ((continuous_word {i}).pow 2) σ
  calc
    _ ≤ ∫ U, 1 - (1-γ)^2/8 * F U ∂μ := by
      exact integral_mono (expectation_integrable (continuous_overlap h0 h1 i) σ)
        ((integrable_const _).sub (hi.const_mul _)) fun U =>
          pointwise h0 h1 i _ (state_norm (edges σ) (proper_edges σ) (embed U))
    _ = 1 - (1-γ)^2/8 * ∫ U, F U ∂μ := by
      rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,
        measureReal_univ_eq_one,one_smul,integral_const_mul]
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hm (by positivity)) _

end
end Paper.ShallowUniform
