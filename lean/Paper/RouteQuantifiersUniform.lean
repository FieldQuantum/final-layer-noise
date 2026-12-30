import Paper.AllToAllBounds
import Paper.AllToAllLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logarithmic-depth qualification in the discussion

The S8 upper bound contains a noise term. Its convergence is equivalent
to a diverging expected replacement count. This equivalence concerns
the displayed bound only. It gives no converse bound for the actual TV.
-/

set_option autoImplicit false
namespace Paper.RouteQuantifiers
open Real Filter Topology
open Paper.AllToAll (expectation noisyError uniform_sampling_log)
noncomputable section

variable {ι : Type*} {l : Filter ι} {n d : ι → ℕ} {γ : ι → ℝ}

/-- For a physical replacement rate the S8 noise term is bounded
between two exponentials in the expected number of replacements. -/
theorem noise_term_bounds (m : ℕ) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) :
    exp (-(m*g)) ≤ (1-g/2)^m ∧ (1-g/2)^m ≤ exp (-(m*g)/2) := by
  have hp : 0 ≤ 1-g/2 := by linarith
  have he : exp (-g) ≤ 1-g/2 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp g) hp)
    nlinarith [mul_nonneg hg (sub_nonneg.mpr hg')]
  constructor
  · rw [← mul_neg,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le he _
  · have h : 4 * log (1/(1:ℝ)) ≤ m*g := by
      simpa using mul_nonneg (Nat.cast_nonneg m) hg
    rw [← neg_mul]
    exact (AllToAll.depol_exp_threshold zero_lt_one hg' h).1

/-- Even if the depth can be made arbitrarily large, the noise part
of the S8 certificate tends to zero exactly under this count condition. -/
theorem noise_term_iff (h₀ : ∀ i, 0 ≤ γ i) (h₁ : ∀ i, γ i ≤ 1) :
    Tendsto (fun i => (1-γ i/2)^(n i)) l (𝓝 0) ↔
    Tendsto (fun i => (n i:ℝ)*γ i) l atTop := by
  constructor
  · intro h
    refine tendsto_atTop.mpr ?_
    intro A
    filter_upwards [h.eventually_lt_const (exp_pos (-A))] with i hi
    have hlt := exp_lt_exp.mp ((noise_term_bounds (n i) (h₀ i) (h₁ i)).1.trans_lt hi)
    exact (neg_lt_neg_iff.mp hlt).le
  · intro h
    have ht : Tendsto (fun i => exp (-((n i:ℝ)*γ i)/2)) l (𝓝 0) := by
      simp only [neg_div]
      exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (h.atTop_div_const (by norm_num : (0:ℝ) < 2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
    · exact fun i => (exp_pos _).le.trans (noise_term_bounds (n i) (h₀ i) (h₁ i)).1
    · exact fun i => (noise_term_bounds (n i) (h₀ i) (h₁ i)).2

/-- A vanishing physical rate for which the displayed right side of
S8 is bounded away from zero at every even size and every accuracy. -/
theorem reciprocal_rate :
    Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) ∧
      ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, exp (-1) ≤ (1-(m:ℝ)⁻¹/2)^m + ε^2 := by
  refine ⟨tendsto_natCast_atTop_atTop.inv_tendsto_atTop,?_⟩
  intro m hm ε
  have h : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have ht := (noise_term_bounds m (by positivity) (inv_le_one_of_one_le₀ h)).1
  rw [mul_inv_cancel₀ (zero_lt_one.trans_le h).ne'] at ht
  exact ht.trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Explicit depth and rate coefficients for any prescribed inverse
power. The expectation includes both matchings and Haar gates. -/
theorem uniform_inverse {a : ℝ} (ha : 0 < a)
    (h₀ : ∀ i, 0 ≤ γ i) (h₁ : ∀ i, γ i ≤ 1)
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hd : ∀ᶠ i in l, 100*(1+a)*log (n i) ≤ (d i : ℝ))
    (hr : ∀ᶠ i in l, 4*a*log (n i) ≤ (n i:ℝ)*γ i) :
    ∀ᶠ i in l, expectation (d i) (noisyError (V := Fin (n i)) (h₀ i) (h₁ i)) ≤
      (n i:ℝ)^(-a) := by
  have ht : Tendsto (fun i => (n i:ℝ)^(-a)) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [he,hd,hr,tendsto_atTop.mp hn 2,
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i he' hd' hr' hn' ht'
  have hp : (0:ℝ) < n i := Nat.cast_pos.mpr (by omega)
  have hdepth : 100 * log ((n i:ℝ)/(n i:ℝ)^(-a)) ≤ d i := by
    rw [log_div hp.ne' (by positivity),log_rpow hp]
    linarith
  apply ((uniform_sampling_log he' hn' (by positivity) ht' hdepth).2 _ (h₀ i) (h₁ i)).2
  rw [one_div,log_inv,log_rpow hp]
  linarith

/-- For any positive logarithmic loss coefficient and any depth
coefficient above 100, a positive inverse power is certified. -/
theorem uniform_any_coefficient {b c : ℝ} (hb : 100 < b) (hc : 0 < c)
    (h₀ : ∀ i, 0 ≤ γ i) (h₁ : ∀ i, γ i ≤ 1)
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hd : ∀ᶠ i in l, b*log (n i) ≤ (d i : ℝ))
    (hr : ∀ᶠ i in l, c*log (n i) ≤ (n i:ℝ)*γ i) :
    let a := min ((b-100)/100) (c/4)
    0 < a ∧ ∀ᶠ i in l, expectation (d i) (noisyError (V := Fin (n i)) (h₀ i) (h₁ i)) ≤
      (n i:ℝ)^(-a) := by
  intro a
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  refine ⟨ha,uniform_inverse ha h₀ h₁ hn he ?_ ?_⟩
  · have hl : a ≤ (b-100)/100 := min_le_left _ _
    exact hd.mono fun i h => (mul_le_mul_of_nonneg_right (by linarith : 100*(1+a) ≤ b)
      (log_natCast_nonneg (n i))).trans h
  · have hl : a ≤ c/4 := min_le_right _ _
    exact hr.mono fun i h => (mul_le_mul_of_nonneg_right (by linarith : 4*a ≤ c)
      (log_natCast_nonneg (n i))).trans h

end
end Paper.RouteQuantifiers
