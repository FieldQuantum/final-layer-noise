import Paper.RouteQuantifiersAdvice

/-!
# Accuracy quantifiers and common subsequences

Forbidding even a small positive inverse power is stronger than
forbidding one prescribed accuracy. The former yields a little-o
conclusion, on a subsequence in the absence of an eventual lower bound.
The converse positive statement gives one sequence of sizes working
for every fixed inverse power, with the polynomial allowed to depend
on that power.
-/

set_option autoImplicit false
namespace Paper.RouteQuantifiers
open Real Filter Asymptotics
open Paper.DepthGeometry (Cyclic)
open Paper.ChannelsConcrete (QubitChannel gammaEff)
open Paper.ReviewS8square (Queries Access Sampled)
noncomputable section

variable {P : Type*} {W : ℕ → Type*}
  {test : ℕ → P → ∀ L : ℕ, W L → ℕ → Prop} {empty : ∀ L, W L}
  {σ : ℕ → Fin 4} {d T j : ℕ} {N : ℕ → QubitChannel} {o : ∀ L, Queries σ L d}

private theorem norm_bound {c : ℝ} (hc : 0 < c) {x : ℝ} {M : QubitChannel}
    (h : gammaEff M ≤ c * x) : ‖gammaEff M‖ ≤ c * ‖x‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Heterogeneous.channel_bounds M).1.1]
  exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self x) hc.le)

/-- Eventual failure for every reciprocal exponent, even though each
cutoff can depend on the exponent, forces little-o on the full sequence. -/
theorem superpolynomial_all_powers (hd : 550 ≤ d) (hσ : Cyclic σ)
    (ho : ∀ r : ℕ, 1 ≤ r → ∀ᶠ L in atTop, Access T j (N L) (o L) (rootError r L))
    (hi : ∀ r : ℕ, 1 ≤ r → IncludesWindow (test r) empty N o (rootError r))
    (hs : ∀ r : ℕ, 1 ≤ r → Superpolynomial (test r)) :
    (fun L => gammaEff (N L)) =o[atTop] logScale := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨r,hr,_,_,_,_,h,_⟩ := any_inverse_budget hd hσ ho hi c hc
  exact (h (hs r hr)).mono fun _ hL => norm_bound hc hL.1.le

/-- If no reciprocal exponent admits eventual polynomial success, one
can extract a *single* strictly increasing sequence on which the rate
is little-o of log n/n. No monotonicity of the channel family is used. -/
theorem no_family_all_powers (hd : 550 ≤ d) (hσ : Cyclic σ)
    (ho : ∀ r : ℕ, 1 ≤ r → ∀ᶠ L in atTop, Access T j (N L) (o L) (rootError r L))
    (hi : ∀ r : ℕ, 1 ≤ r → IncludesWindow (test r) empty N o (rootError r))
    (hn : ∀ r : ℕ, 1 ≤ r → NoPolynomialFamily (test r)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (fun i => gammaEff (N (s i))) =o[atTop] (fun i => logScale (s i)) := by
  have hf (i : ℕ) : ∃ᶠ L in atTop, ‖gammaEff (N L)‖ ≤ (1/((i:ℝ)+1)) * ‖logScale L‖ := by
    have hc : 0 < 1/((i:ℝ)+1) := by positivity
    obtain ⟨r,hr,_,_,_,_,_,h⟩ := any_inverse_budget hd hσ ho hi _ hc
    obtain ⟨s,hs,hu⟩ := h (hn r hr)
    exact frequently_atTop.mpr fun m => ⟨s m,hs.id_le m,norm_bound hc (hu m).1.le⟩
  obtain ⟨s,hs,h⟩ := extraction_forall_of_frequently hf
  refine ⟨s,hs,isLittleO_iff.mpr ?_⟩
  intro c hc
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hc] with i hi'
  exact (h i).trans (mul_le_mul_of_nonneg_right hi' (norm_nonneg _))

/-- Failure of a big-O upper bound is weaker than a superlogarithmic
loss count on all sizes, but yields one subsequence beating all constants. -/
theorem large_rate_subsequence (h : ¬ (fun L => gammaEff (N L)) =O[atTop] logScale) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ c : ℝ, ∀ᶠ i in atTop, c * logScale (s i) ≤ gammaEff (N (s i)) := by
  have hf (k : ℕ) : ∃ᶠ L in atTop, ((k:ℝ)+1) * logScale L < gammaEff (N L) := by
    by_contra h'
    apply h
    exact IsBigO.of_bound ((k:ℝ)+1) ((not_frequently.mp h').mono fun _ hL =>
      norm_bound (by positivity) (le_of_not_gt hL))
  obtain ⟨s,hs,hg⟩ := extraction_forall_of_frequently hf
  refine ⟨s,hs,?_⟩
  intro c
  filter_upwards [eventually_ge_atTop 1,tendsto_atTop.mp
    (tendsto_natCast_atTop_atTop (R := ℝ)) c] with i hi hc
  have hn := size_ge_one (hi.trans (hs.id_le _))
  have hp : 0 ≤ logScale (s i) := div_nonneg (log_nonneg hn) (zero_le_one.trans hn)
  exact (mul_le_mul_of_nonneg_right (hc.trans (le_add_of_nonneg_right zero_le_one)) hp).trans
    (hg i).le

/-- The good subsequence is chosen before the target exponent.
The sampler uses the prescribed inverse-accuracy input at each size. -/
theorem all_powers_subsequence (hd : 550 ≤ d) (hσ : Cyclic σ)
    (ho : ∀ a : ℝ, 0 < a → ∀ᶠ L in atTop,
      Access T j (N L) (o L) (size L ^ (-a)))
    (h : ¬ (fun L => gammaEff (N L)) =O[atTop] logScale) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ a : ℝ, 0 < a → ∃ K B q : ℕ, 0 < K ∧
      ∀ᶠ i in atTop, Sampled K B q (N (s i)) (o (s i)) (size (s i) ^ (-a)) := by
  obtain ⟨s,hs,hg⟩ := large_rate_subsequence h
  refine ⟨s,hs,?_⟩
  intro a ha
  obtain ⟨K,B,q,A,hK,_,H⟩ := ReviewS8square.inverse_power hd hσ T j ha
  refine ⟨K,B,q,hK,?_⟩
  filter_upwards [eventually_ge_atTop 1,hs.tendsto_atTop.eventually (ho a ha),hg A]
    with i hi ho' hg'
  exact H (s i) (N (s i)) (o (s i)) (hi.trans (hs.id_le i)) ho' hg'

end
end Paper.RouteQuantifiers
