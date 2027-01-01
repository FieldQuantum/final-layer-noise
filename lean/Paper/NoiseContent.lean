import Paper.NoiseContentRange

/-!
# S5. Maximum input-independent weight in a binary readout

The upper bound holds even if the remaining input-dependent probability
is an arbitrary function of the density matrix. A projective measurement
realizes the bound as a decomposition of the two effects.
-/

set_option autoImplicit false
namespace Paper.NoiseContent
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.EffectPrecision (spectral original)
open scoped ComplexOrder Matrix
noncomputable section

variable {ρ M : Mat Qubit} {a b g q : ℝ} {N : QubitChannel}

theorem effect1_spectral (N : QubitChannel) :
    effect1 N = spectral (eigenUnitary N) (1-lamHi N) (1-lamLo N) := by
  have h : effect1 N = 1 - effect0 N := by rw [eq_sub_iff_add_eq, add_comm, effect0_add_effect1]
  have hs : spectral (eigenUnitary N) 1 1 = 1 := by simp [spectral_scalar]
  rw [h, original, ← hs, spectral_sub]

theorem effect0_sub_psd_iff (N : QubitChannel) (r : ℝ) :
    (effect0 N - (r:ℂ) • (1 : Mat Qubit)).PosSemidef ↔ r ≤ lamLo N := by
  rw [original, ← spectral_scalar (eigenUnitary N), spectral_sub, spectral_psd_iff,
    sub_nonneg, sub_nonneg]
  exact ⟨And.right,fun h => ⟨h.trans (lam_bounds N).2.1,h⟩⟩

theorem effect1_sub_psd_iff (N : QubitChannel) (r : ℝ) :
    (effect1 N - (r:ℂ) • (1 : Mat Qubit)).PosSemidef ↔ r ≤ 1-lamHi N := by
  rw [effect1_spectral, ← spectral_scalar (eigenUnitary N), spectral_sub, spectral_psd_iff,
    sub_nonneg, sub_nonneg]
  exact ⟨And.left,fun h => ⟨h,h.trans (sub_le_sub_left (lam_bounds N).2.1 1)⟩⟩

theorem greatest_identity_parts (N : QubitChannel) :
    IsGreatest {r : ℝ | 0 ≤ r ∧ (effect0 N - (r:ℂ) • (1 : Mat Qubit)).PosSemidef}
      (lamLo N) ∧
    IsGreatest {r : ℝ | 0 ≤ r ∧ (effect1 N - (r:ℂ) • (1 : Mat Qubit)).PosSemidef}
      (1-lamHi N) := by
  obtain ⟨hl,_,hh⟩ := lam_bounds N
  simp only [effect0_sub_psd_iff, effect1_sub_psd_iff]
  exact ⟨⟨⟨hl,le_rfl⟩,fun _ h => h.2⟩,⟨⟨sub_nonneg.mpr hh,le_rfl⟩,fun _ h => h.2⟩⟩

/-- A biased coin of weight g returns zero with probability q. -/
def IndependentPart (p : Mat Qubit → ℝ) (g q : ℝ) : Prop :=
  g ∈ Set.Icc (0:ℝ) 1 ∧ q ∈ Set.Icc (0:ℝ) 1 ∧
    ∃ f : Mat Qubit → ℝ, ∀ ρ, IsState ρ →
      f ρ ∈ Set.Icc (0:ℝ) 1 ∧ p ρ = (1-g)*f ρ + g*q

/-- The same decomposition required as an operator identity with a binary POVM. -/
def EffectPart (N : QubitChannel) (g q : ℝ) : Prop :=
  g ∈ Set.Icc (0:ℝ) 1 ∧ q ∈ Set.Icc (0:ℝ) 1 ∧
    ∃ A B : Mat Qubit, A.PosSemidef ∧ B.PosSemidef ∧ A+B = 1 ∧
      effect0 N = ((1-g : ℝ) : ℂ) • A + ((g*q : ℝ) : ℂ) • (1 : Mat Qubit) ∧
      effect1 N = ((1-g : ℝ) : ℂ) • B + ((g*(1-q) : ℝ) : ℂ) • (1 : Mat Qubit)

theorem expect_nonneg (h : M.PosSemidef) (hρ : IsState ρ) : 0 ≤ expect M ρ := by
  obtain ⟨W,a,b,he⟩ := exists_spectral h.isHermitian
  rw [he, spectral_psd_iff] at h
  rw [he]
  obtain ⟨p,⟨hp,hp'⟩,hf⟩ := expect_convex W a b hρ
  rw [hf]
  exact add_nonneg (mul_nonneg h.1 hp) (mul_nonneg h.2 (sub_nonneg.mpr hp'))

theorem EffectPart.independent (h : EffectPart N g q) : IndependentPart (report N) g q := by
  obtain ⟨hg,hq,A,B,ha,hb,hs,he,_⟩ := h
  refine ⟨hg,hq,expect A,fun ρ hρ => ⟨⟨expect_nonneg ha hρ,?_⟩,?_⟩⟩
  · have hsum : expect A ρ + expect B ρ = 1 := by
      rw [expect, expect, ← Complex.add_re, ← trace_add, ← Matrix.add_mul, hs, one_mul, hρ.2]
      rfl
    linarith [expect_nonneg hb hρ]
  · rw [report_eq_expect, he, expect, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      one_mul, trace_add, trace_smul, trace_smul, hρ.2]
    simp [expect]

theorem IndependentPart.bounds {p : Mat Qubit → ℝ} (h : IndependentPart p g q)
    (hρ : IsState ρ) : g*q ≤ p ρ ∧ p ρ ≤ 1-g+g*q := by
  obtain ⟨hg,_,f,hf⟩ := h
  obtain ⟨⟨hf,hf'⟩,he⟩ := hf ρ hρ
  have h' := sub_nonneg.mpr hg.2
  rw [he]
  exact ⟨le_add_of_nonneg_left (mul_nonneg h' hf),
    add_le_add_right (mul_le_of_le_one_right h' hf') _⟩

theorem IndependentPart.weight_le {p : Mat Qubit → ℝ} (h : IndependentPart p g q)
    {τ : Mat Qubit} (hρ : IsState ρ) (hτ : IsState τ) :
    g ≤ 1 - (p ρ - p τ) := by
  linarith [(h.bounds hρ).2,(h.bounds hτ).1]

theorem IndependentPart.le_gammaEff (h : IndependentPart (report N) g q) : g ≤ gammaEff N := by
  obtain ⟨ρ,τ,hρ,hτ,_,_,h₁,h₂⟩ := report_extremes N
  have he := h.weight_le hρ.1 hτ.1
  rw [h₁,h₂] at he
  exact he

theorem maximal_effect_part (N : QubitChannel) :
    EffectPart N (gammaEff N) (fillBias N) := by
  obtain ⟨hl,hm,hh⟩ := lam_bounds N
  obtain ⟨hg,hg',hq,hq',_⟩ := rate_bounds hl hm hh
  let W := eigenUnitary N
  have hp : star W.val * proj0 * W.val = spectral W 1 0 := by
    unfold spectral
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [proj0]
  have hn : star W.val * proj1 * W.val = spectral W 0 1 := by
    unfold spectral
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [proj1]
  refine ⟨⟨hg,hg'⟩,⟨hq,hq'⟩,star W.val * proj0 * W.val,star W.val * proj1 * W.val,
    ?_,?_,?_,concrete_effects_decomposition N⟩
  · rw [hp]
    exact (spectral_pure W).1.1.1
  · rw [hn]
    exact (spectral_pure W).2.1.1
  · rw [← Matrix.add_mul, ← Matrix.mul_add, proj0_add_proj1, mul_one, W.prop.1]

/-- The residual response need not be linear for this maximum to hold. -/
theorem noise_content (N : QubitChannel) :
    IsGreatest {g : ℝ | ∃ q, IndependentPart (report N) g q} (gammaEff N) :=
  ⟨⟨_,(maximal_effect_part N).independent⟩,fun _ ⟨_,h⟩ => h.le_gammaEff⟩

/-- The POVM maximum is attained with complementary eigenprojectors. -/
theorem noise_content_effects (N : QubitChannel) :
    IsGreatest {g : ℝ | ∃ q, EffectPart N g q} (gammaEff N) :=
  ⟨⟨_,maximal_effect_part N⟩,fun _ ⟨_,h⟩ => h.independent.le_gammaEff⟩

theorem bias_unique (hg : 0 < gammaEff N) (h : IndependentPart (report N) (gammaEff N) q) :
    q = fillBias N := by
  obtain ⟨ρ,τ,hρ,hτ,_,_,h₁,h₂⟩ := report_extremes N
  have hlo := (h.bounds hτ.1).1
  have hhi := (h.bounds hρ.1).2
  have he : gammaEff N = 1 - (lamHi N - lamLo N) := rfl
  change q = lamLo N / gammaEff N
  exact (eq_div_iff hg.ne').mpr (by linarith)

theorem zero_rate_bias (hg : gammaEff N = 0) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    EffectPart N (gammaEff N) q := by
  obtain ⟨h,_,A,B,ha,hb,hs,he,he'⟩ := maximal_effect_part N
  refine ⟨h,hq,A,B,ha,hb,hs,?_,?_⟩
  · simpa only [hg, zero_mul] using he
  · simpa only [hg, zero_mul] using he'

theorem unit_rate_scalar (hg : gammaEff N = 1) :
    effect0 N = ((fillBias N : ℝ) : ℂ) • (1 : Mat Qubit) ∧
    effect1 N = ((1-fillBias N : ℝ) : ℂ) • (1 : Mat Qubit) := by
  obtain ⟨_,_,_,_,_,_,_,he,he'⟩ := maximal_effect_part N
  simpa [hg] using And.intro he he'

theorem unit_rate_iff (N : QubitChannel) :
    gammaEff N = 1 ↔ ∀ ρ τ, IsState ρ → IsState τ → report N ρ = report N τ := by
  constructor
  · intro hg ρ τ hρ hτ
    obtain ⟨_,_,f,hf⟩ := (maximal_effect_part N).independent
    rw [(hf ρ hρ).2, (hf τ hτ).2, hg, sub_self, zero_mul, zero_mul]
  · intro h
    obtain ⟨ρ,τ,hρ,hτ,_,_,h₁,h₂⟩ := report_extremes N
    have he := h ρ τ hρ.1 hτ.1
    unfold gammaEff rate
    linarith

end
end Paper.NoiseContent
