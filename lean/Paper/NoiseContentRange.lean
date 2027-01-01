import Paper.NoiseContentState

/-!
# Operational range of a binary qubit measurement

The output entry after the Kraus channel agrees with the expectation of
the adjoint effect. The full interval between its eigenvalues is attained,
and the extremal states are rank-one eigenprojectors.
-/

set_option autoImplicit false
namespace Paper.NoiseContent
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.EffectPrecision (spectral original)
open scoped ComplexOrder Matrix
noncomputable section

variable {ρ M : Mat Qubit} {a b r : ℝ}

def report (N : QubitChannel) (ρ : Mat Qubit) : ℝ :=
  ((applyChannel N ρ) 0 0).re

theorem report_eq_expect (N : QubitChannel) (ρ : Mat Qubit) :
    report N ρ = expect (effect0 N) ρ := by
  rw [expect, trace_mul_comm, effect0, ← trace_dual]
  simp [report, trace, Matrix.diag, proj0, Matrix.mul_apply, Fin.sum_univ_two]

theorem expect_spectral_range (W : Gate Qubit) (hab : b ≤ a) (h : IsState ρ) :
    expect (spectral W a b) ρ ∈ Set.Icc b a := by
  obtain ⟨p,⟨hp,hp'⟩,he⟩ := expect_convex W a b h
  rw [he]
  exact ⟨by nlinarith, by nlinarith⟩

theorem expect_spectral_pure (W : Gate Qubit) (a b : ℝ) :
    expect (spectral W a b) (spectral W 1 0) = a ∧
    expect (spectral W a b) (spectral W 0 1) = b := by
  simp [expect, spectral_mul, spectral_trace]

theorem expect_spectral_image (W : Gate Qubit) (hab : b ≤ a) :
    expect (spectral W a b) '' {ρ | IsState ρ} = Set.Icc b a := by
  ext x
  constructor
  · rintro ⟨ρ,hρ,rfl⟩
    exact expect_spectral_range W hab hρ
  · rintro ⟨hx,hx'⟩
    rcases hab.eq_or_lt with h|h
    · have he := expect_spectral_pure W a b
      exact ⟨_,(spectral_pure W).1.1,he.1.trans (by linarith)⟩
    let p := (x-b)/(a-b)
    have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hx) (sub_pos.mpr h).le
    have hp' : p ≤ 1 := (div_le_one (sub_pos.mpr h)).mpr (by linarith)
    refine ⟨_,spectral_state W hp hp',?_⟩
    rw [expect, spectral_mul, spectral_trace, Complex.ofReal_re]
    have he : p * (a-b) = x-b := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    linarith

theorem report_convex (N : QubitChannel) (h : IsState ρ) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, report N ρ = lamHi N*p + lamLo N*(1-p) := by
  rw [report_eq_expect, original]
  exact expect_convex _ _ _ h

theorem report_range (N : QubitChannel) :
    report N '' {ρ | IsState ρ} = Set.Icc (lamLo N) (lamHi N) := by
  rw [show report N = expect (effect0 N) from funext (report_eq_expect N), original]
  exact expect_spectral_image _ (lam_bounds N).2.1

theorem report_bounds (N : QubitChannel) (h : IsState ρ) :
    lamLo N ≤ report N ρ ∧ report N ρ ≤ lamHi N := by
  rw [report_eq_expect, original]
  exact expect_spectral_range _ (lam_bounds N).2.1 h

theorem spectral_scale (W : Gate Qubit) (a b r : ℝ) :
    (r : ℂ) • spectral W a b = spectral W (r*a) (r*b) := by
  rw [← one_mul (spectral W a b), ← Matrix.smul_mul, ← spectral_scalar W, spectral_mul]

theorem report_extremes (N : QubitChannel) :
    ∃ ρ τ : Mat Qubit, Pure ρ ∧ Pure τ ∧
      effect0 N * ρ = (lamHi N : ℂ) • ρ ∧ effect0 N * τ = (lamLo N : ℂ) • τ ∧
      report N ρ = lamHi N ∧ report N τ = lamLo N := by
  let W := eigenUnitary N
  obtain ⟨h1,h0⟩ := spectral_pure W
  refine ⟨_,_,h1,h0,?_,?_,?_⟩
  · rw [original, spectral_mul, spectral_scale, mul_zero, mul_zero]
  · rw [original, spectral_mul, spectral_scale, mul_zero, mul_zero]
  · rw [report_eq_expect, report_eq_expect, original]
    exact expect_spectral_pure _ _ _

theorem report_gap (N : QubitChannel) :
    IsGreatest {r : ℝ | ∃ ρ τ, IsState ρ ∧ IsState τ ∧ |report N ρ - report N τ| = r}
      (lamHi N - lamLo N) := by
  obtain ⟨ρ,τ,hρ,hτ,_,_,h₁,h₂⟩ := report_extremes N
  refine ⟨⟨ρ,τ,hρ.1,hτ.1,?_⟩,?_⟩
  · rw [h₁,h₂,abs_of_nonneg (sub_nonneg.mpr (lam_bounds N).2.1)]
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    obtain ⟨hx,hx'⟩ := report_bounds N hx
    obtain ⟨hy,hy'⟩ := report_bounds N hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end Paper.NoiseContent
