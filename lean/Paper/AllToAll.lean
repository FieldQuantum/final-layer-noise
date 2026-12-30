import Paper.AllToAllProduct
import Paper.AllToAllConstants

/-! # S8. Uniform sampling at logarithmic depth on the complete graph

The depth threshold is independent of n, the mask, the readout rate and the
target error. The probability law is independent uniform perfect matchings
followed by independent SU(4) Haar gates applied to the zero state. -/
set_option autoImplicit false

namespace Paper.AllToAll
open Finset Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.Sampler
open Paper.SquareFar (uniform)
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ} {ε γ : ℝ}

/-- TV of the retained marginal against the independent fair sampler. -/
def fixedError (S : Finset V) (ψ : State V) : ℝ :=
  tv (marginalDist (bornProb ψ) (univ \ S)) (uniform ↥(univ \ S))

/-- TV after the physical depolarizing channel at readout. -/
def noisyError (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ψ : State V) : ℝ :=
  tv (noisyBorn (depolarizingChannel γ h0 h1) ψ) (uniform V)

theorem continuous_fixedError (S : Finset V) : Continuous (fixedError S) := by
  unfold fixedError tv marginalDist marginalOn bornProb
  refine (continuous_finset_sum _ fun y _ => ?_).div_const _
  exact ((continuous_finset_sum _ fun x _ =>
    ((continuous_apply (configBoolEquiv V x)).norm).pow 2).sub continuous_const).abs

theorem continuous_noisyError (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    Continuous (noisyError (V := V) h0 h1) := by
  unfold noisyError
  simp_rw [SquareFar.noisyBorn_depolarizing]
  unfold tv SquareFar.depol push bornProb
  refine (continuous_finset_sum _ fun y _ => ?_).div_const _
  exact ((continuous_finset_sum _ fun x _ =>
    (((continuous_apply (configBoolEquiv V x)).norm).pow 2).mul continuous_const).sub
      continuous_const).abs

/-- Fixed-set estimate at any depth where the full collision test has decayed. -/
theorem uniform_fixed_of_mass (heven : Even (Fintype.card V)) (hd : 0 < d)
    (hm : Z V d ≤ 2 + ε^2) (S : Finset V) :
    4 * expectation d (fun ψ => fixedError S ψ ^ 2) ≤ (1/2 : ℝ)^S.card + ε^2 := by
  let F (A : Finset ↥(univ \ S)) (ψ : State V) := walsh (bornProb ψ) (A.image Subtype.val)^2
  have hF (A) : Continuous (F A) := (continuous_word _).pow 2
  have h := expectation_mono d
    (f := fun ψ => 4 * fixedError S ψ ^ 2 + 1) (g := fun ψ => ∑ A, F A ψ)
    ((continuous_const.mul ((continuous_fixedError S).pow 2)).add continuous_const)
    (continuous_finset_sum _ fun A _ => hF A)
    (fun ψ hψ => le_sub_iff_add_le.mp (marginal_tv (bornProb_sum ψ hψ) _))
  rw [expectation_add d (continuous_const.mul ((continuous_fixedError S).pow 2)) continuous_const,
    expectation_const heven, expectation_mul,expectation_sum d F hF] at h
  unfold F at h
  simp_rw [expectation_word_square hd] at h
  exact (le_sub_iff_add_le.mpr h).trans (marginal_collision_bound hm S)


/-- Annealed mean square after independent readout depolarization. -/
theorem uniform_noise_of_mass (heven : Even (Fintype.card V)) (hd : 0 < d)
    (hm : Z V d ≤ 2 + ε^2) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    4 * expectation d (fun ψ : State V => noisyError h0 h1 ψ ^ 2) ≤
      (1-γ/2)^Fintype.card V + ε^2 := by
  let F (S : Finset V) (ψ : State V) := maskWeight γ S * fixedError S ψ ^ 2
  have hF (S : Finset V) : Continuous (F S) :=
    continuous_const.mul ((continuous_fixedError S).pow 2)
  have h : expectation d (fun ψ : State V => noisyError h0 h1 ψ ^ 2) ≤
      expectation d (fun ψ => ∑ S, F S ψ) := by
    apply expectation_mono d ((continuous_noisyError h0 h1).pow 2)
      (continuous_finset_sum _ fun S _ => hF S)
    intro ψ _
    rw [noisyError,SquareFar.noisyBorn_depolarizing]
    exact mask_tv_sq h0 h1 (bornProb ψ)
  rw [expectation_sum d F hF] at h
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans
  calc
    _ ≤ ∑ S : Finset V, maskWeight γ S * ((1/2 : ℝ)^S.card + ε^2) := by
      rw [mul_sum]
      refine sum_le_sum fun S _ => ?_
      have hw : 0 ≤ maskWeight γ S :=
        mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)
      unfold F
      rw [expectation_mul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (uniform_fixed_of_mass heven hd hm S) hw
    _ = _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul, mask_sum, one_mul,mask_half_moment]

theorem mean_of_square (heven : Even (Fintype.card V)) (hε : 0 < ε)
    {f : State V → ℝ} (hf : Continuous f)
    (hs : 4 * expectation d (fun ψ => f ψ ^ 2) ≤ ε^2 + ε^2) :
    expectation d f ≤ ε / √2 ∧ ε / √2 ≤ ε := by
  have h₂ : 1 ≤ √(2:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  have he : expectation d f ^ 2 ≤ (ε / √2) ^ 2 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [expectation_jensen heven d hf]
  exact ⟨(le_abs_self _).trans ((sq_le_sq.mp he).trans_eq (abs_of_nonneg (by positivity))),
    div_le_self hε.le h₂⟩


/-- The two mean-square inequalities and the threshold corollaries for
the retained and the depolarized output laws. -/
def SamplingBounds (n d : ℕ) (ε : ℝ) : Prop :=
    (∀ S : Finset (Fin n),
      4 * expectation d (fun ψ => fixedError S ψ ^ 2) ≤ (1/2 : ℝ)^S.card + ε^2 ∧
      (2 * (log (1/ε) / log 2) ≤ (S.card : ℝ) →
        expectation d (fixedError S) ≤ ε)) ∧
    (∀ (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1),
      4 * expectation d (fun ψ : State (Fin n) => noisyError h0 h1 ψ ^ 2) ≤
        (1-γ/2)^n + ε^2 ∧
      (4 * log (1/ε) ≤ n * γ →
        expectation d (noisyError (V := Fin n) h0 h1) ≤ ε))

theorem uniform_sampling_of_mass {n : ℕ} (hv : Even (Fintype.card (Fin n)))
    (hε : 0 < ε) (hpos : 0 < d) (hm : Z (Fin n) d ≤ 2 + ε^2) :
    SamplingBounds n d ε := by
  constructor
  · intro S
    have h := uniform_fixed_of_mass hv hpos hm S
    refine ⟨h,fun hk => ?_⟩
    have hs := mean_of_square hv hε (continuous_fixedError S)
      (h.trans (add_le_add (fixed_threshold hε hk) le_rfl))
    exact hs.1.trans hs.2
  · intro γ h0 h1
    have h := uniform_noise_of_mass hv hpos hm h0 h1
    rw [Fintype.card_fin] at h
    refine ⟨h,fun hr => ?_⟩
    have hs := mean_of_square hv hε (continuous_noisyError h0 h1)
      (h.trans (add_le_add (depol_threshold hε h1 hr) le_rfl))
    exact hs.1.trans hs.2

/-- The smaller explicit two-interval depth using the exact Hölder exponent. -/
theorem uniform_sampling_sufficientDepth {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (hε : 0 < ε) (hd : sufficientDepth n ε ≤ d) : SamplingBounds n d ε := by
  have hv : Even (Fintype.card (Fin n)) := by rwa [Fintype.card_fin]
  obtain ⟨hpos,hm⟩ := mass_sufficientDepth hv (by rwa [Fintype.card_fin]) hε
    (d := d) (by rwa [Fintype.card_fin])
  exact uniform_sampling_of_mass hv hε hpos hm

/-- Using the exact two-interval interpolation one can take C = 100. -/
theorem uniform_sampling_log {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (hε : 0 < ε) (hε' : ε < 1/2) (hd : 100 * log ((n : ℝ)/ε) ≤ d) :
    SamplingBounds n d ε :=
  uniform_sampling_sufficientDepth heven hn hε
    (by exact_mod_cast (sufficientDepth_le_log hn hε hε').trans hd)

/-- S8 with the existential constant and quantifiers in manuscript order. -/
theorem uniform_sampling_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ) (ε : ℝ), Even n → 2 ≤ n →
      0 < ε → ε < 1/2 → C * log ((n : ℝ)/ε) ≤ d → SamplingBounds n d ε :=
  ⟨100,by norm_num,fun _ _ _ he hn hε hε' hd => uniform_sampling_log he hn hε hε' hd⟩

/-- S8, proposition on independent uniform sampling. The explicit constant 1000
works for natural logarithms. For a discarded set the law is uniform on all
retained sites. For readout noise the law is uniform on the full register. -/
theorem uniform_sampling {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (hε : 0 < ε) (hε' : ε < 1/2) (hd : 1000 * log ((n : ℝ)/ε) ≤ d) :
    (∀ S : Finset (Fin n),
      4 * expectation d (fun ψ => fixedError S ψ ^ 2) ≤ (1/2 : ℝ)^S.card + ε^2 ∧
      (2 * (log (1/ε) / log 2) ≤ (S.card : ℝ) →
        expectation d (fixedError S) ≤ ε)) ∧
    (∀ (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1),
      4 * expectation d (fun ψ : State (Fin n) => noisyError h0 h1 ψ ^ 2) ≤
        (1-γ/2)^n + ε^2 ∧
      (4 * log (1/ε) ≤ n * γ →
        expectation d (noisyError (V := Fin n) h0 h1) ≤ ε)) := by
  have hv : Even (Fintype.card (Fin n)) := by rwa [Fintype.card_fin]
  exact uniform_sampling_of_mass hv hε (depth_split hn hε hε' hd).1
    (mass_depth hv (by rwa [Fintype.card_fin]) hε hε' (d := d) (by rwa [Fintype.card_fin]))

end
end Paper.AllToAll
