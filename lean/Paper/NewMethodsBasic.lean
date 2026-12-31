import Paper.ReviewS8squareDecay
import Paper.ReviewBandchainKernel

/-!
# The arXiv prediction bound for one specified target

The two estimates in Methods concern different quantities. The basic
bound is for the original physical prefix, long before introducing either
of the two band comparisons. Here it follows directly from the reverse
prefix estimate at the exact sampler law. The bound includes every
lattice size, both endpoint mask rates and every cyclic gate schedule.
-/
set_option autoImplicit false
namespace Paper.NewMethods
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.SpecialUnitary (embed productHaar SU4)
open Paper.ReviewS8square (maskShift mean_shift)
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L d w : ℕ} {C c γ : ℝ} {σ : ℕ → Fin 4}

/-- Mean absolute change of the conditional probability of one. A missing
target contributes zero. Each history has its original Born weight. -/
def bitShift (σ : ℕ → Fin 4) (d w : ℕ) (γ : ℝ) (i : Site L)
    (U : Index σ L d → SU4) : ℝ :=
  let p := born σ L d (embed U)
  ∑ S : Finset (Site L), maskWeight γ S *
    (if i ∈ univ \ S then ∑ x, p x *
      |condBitOn p ((univ \ S) ∩ pastOf i) i x true -
        condBitOn p (retainedWindow (univ \ S) w i) i x true| else 0)

theorem bit_eq (σ : ℕ → Fin 4) (d w : ℕ) (γ : ℝ) (i : Site L) :
    bitShift σ d w γ i = fun U => maskShift σ d w γ i U / 2 := by
  funext U
  unfold bitShift maskShift
  rw [Finset.sum_div]
  exact sum_congr rfl fun S _ => by rw [mul_div_assoc, ReviewBandchain.deltaSite_bit]

/-- Main text Eq. (10) and SM 1725. The first bound before weakening
retains the sharper dependence on the mean replacement count. -/
theorem basic_of_scale (h : GroupAssembly.Scale σ d C c) (hL : 1 ≤ L) (hw : w ≤ L/4)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (i : Site L) :
    let μ := productHaar (Index σ L d)
    let n : ℝ := ↑(L*L)
    let f := bitShift σ d w γ i
    let g := maskShift σ d w γ i
    Integrable f μ ∧ Integrable g μ ∧
    (∫ U, f U ∂μ) ≤ 2*C*(n*exp (-c*w)+exp (-c*(n*γ))) ∧
    (∫ U, f U ∂μ) ≤ 2*C*n^2*(exp (-c*w)+exp (-c*(n*γ))) ∧
    (∫ U, g U ∂μ) ≤ 4*C*n^2*(exp (-c*w)+exp (-c*(n*γ))) := by
  intro μ n f g
  obtain ⟨hi,_,hmean⟩ := mean_shift h hL hw h₀ h₁ i
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Nat.mul_pos hL hL
  have hx : n ≤ n^2 := le_self_pow₀ hn (by decide)
  have hs : n*exp (-c*w)+exp (-c*(n*γ)) ≤ n^2*(exp (-c*w)+exp (-c*(n*γ))) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hx (exp_pos _).le)
      (le_mul_of_one_le_left (exp_pos _).le (hn.trans hx))
  have hC : 0 < C := zero_lt_one.trans_le h.large
  have hmean' := hmean.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  unfold f
  rw [bit_eq]
  refine ⟨hi.div_const _,hi,?_,?_,?_⟩
  · rw [integral_div]
    linarith only [hmean]
  · rw [integral_div]
    linarith only [hmean']
  · exact hmean'.trans_eq (by ring)

theorem basic_site (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 → ∀ i : Site L,
      let μ := productHaar (Index σ L d)
      let n : ℝ := ↑(L*L)
      let f := bitShift σ d w γ i
      let g := maskShift σ d w γ i
      Integrable f μ ∧ Integrable g μ ∧
      (∫ U, f U ∂μ) ≤ C*n^2*(exp (-c*w)+exp (-c*(n*γ))) ∧
      (∫ U, g U ∂μ) ≤ 2*C*n^2*(exp (-c*w)+exp (-c*(n*γ))) := by
  obtain ⟨C,c,hC,hc,h⟩ := LiteralScale.uniform_scale hd
  refine ⟨2*C,c,by linarith,hc,?_⟩
  intro σ hσ L w γ hL hw h₀ h₁ i μ n f g
  obtain ⟨hf,hg,_,h₁',h₂'⟩ := basic_of_scale (h hσ) hL hw h₀ h₁ i
  exact ⟨hf,hg,h₁',h₂'.trans_eq (by rw [show 2*(2*C) = 4*C by ring])⟩

end
end Paper.NewMethods
