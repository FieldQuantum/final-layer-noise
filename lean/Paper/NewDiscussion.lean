import Paper.RouteQuantifiersOscillation

/-!
# Fixed accuracy and the quantifiers in arXiv Discussion, main line 370

Here n = L² and the error is mean TV. The comparison class must contain
the implemented window sampler at the chosen accuracy. An eventual
superpolynomial lower bound and the absence of a family that works at
all large sizes have different consequences for oscillating channels.
-/

set_option autoImplicit false
namespace Paper.NewDiscussion
open Real Filter Topology Asymptotics Paper.RouteQuantifiers
open Paper.ChannelsConcrete (QubitChannel gammaEff)
open Paper.DepthGeometry (Cyclic)
open Paper.ReviewS8square (Queries Access Sampled)
noncomputable section

variable {P : Type*} {W : ℕ → Type*}
  {ok : P → ∀ L : ℕ, W L → ℕ → Prop} {empty : ∀ L, W L}
  {σ : ℕ → Fin 4} {d T j : ℕ} {ε : ℝ}
  {N : ℕ → QubitChannel} {o : ∀ L, Queries σ L d}

private theorem bounded {A : ℝ} {L : ℕ} (hL : 1 ≤ L)
    (h : gammaEff (N L) < A * (size L)⁻¹) : size L * gammaEff (N L) < A := by
  have hp := zero_lt_one.trans_le (size_ge_one hL)
  rw [← div_eq_mul_inv, lt_div_iff₀ hp, mul_comm] at h
  exact h

/-- Failure of every polynomial budget eventually bounds the expected
replacement count eventually. Failure on arbitrarily large sizes alone
only entails a bound along a strictly increasing sequence. The same A
works both ways. -/
theorem fixed_necessary (hd : 550 ≤ d) (hσ : Cyclic σ)
    (he : 0 < ε) (he' : ε ≤ 1) (ho : ∀ᶠ L in atTop, Access T j (N L) (o L) ε)
    (hi : IncludesWindow ok empty N o (fun _ => ε)) :
    ∃ A : ℝ, 0 < A ∧
      (Superpolynomial ok →
        (∀ᶠ L in atTop, size L * gammaEff (N L) < A) ∧
        (fun L => gammaEff (N L)) =O[atTop] (fun L => (size L)⁻¹)) ∧
      (NoPolynomialFamily ok → ∃ s : ℕ → ℕ, StrictMono s ∧
        ∀ i, size (s i) * gammaEff (N (s i)) < A) := by
  obtain ⟨A,hA,_,_,_,_,hs,hf⟩ := fixed_budget hd hσ he he' ho hi
  refine ⟨A,hA,?_,?_⟩
  · intro h
    constructor
    · filter_upwards [eventually_ge_atTop 1,hs h] with L hL hγ
      exact bounded hL hγ.1
    · apply IsBigO.of_bound A
      filter_upwards [hs h] with L hγ
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
        (Heterogeneous.channel_bounds (N L)).1.1]
      exact hγ.1.le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA.le)
  · intro h
    obtain ⟨s,hs',hγ⟩ := hf h
    refine ⟨fun i => s (i+1),fun i j hij => hs' (Nat.succ_lt_succ hij),?_⟩
    exact fun i => bounded ((show 1 ≤ i+1 by omega).trans (hs'.id_le _)) (hγ _).1

/-- Without an eventual O(1/n) bound one subsequence has diverging
expected replacement count. No monotonicity of the rate is needed. -/
theorem diverging_count (h : ¬ (fun L => gammaEff (N L)) =O[atTop]
    (fun L => (size L)⁻¹)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun i => size (s i) * gammaEff (N (s i))) atTop atTop := by
  have hf (k : ℕ) : ∃ᶠ L in atTop, (k:ℝ) < size L * gammaEff (N L) := by
    by_contra h'
    apply h
    apply IsBigO.of_bound (k:ℝ)
    filter_upwards [eventually_ge_atTop 1,not_frequently.mp h'] with L hL hγ
    have hp := zero_lt_one.trans_le (size_ge_one hL)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
      (Heterogeneous.channel_bounds (N L)).1.1,abs_of_pos (inv_pos.mpr hp),
      ← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
    exact le_of_not_gt hγ
  obtain ⟨s,hs,hg⟩ := extraction_forall_of_frequently hf
  exact ⟨s,hs,tendsto_atTop_mono (fun i => (hg i).le) tendsto_natCast_atTop_atTop⟩

/-- The favorable sequence can be chosen before the fixed accuracy.
Each accuracy gets one program, tape bound and time bound. -/
theorem all_fixed_subsequence (hd : 550 ≤ d) (hσ : Cyclic σ)
    (ho : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ L in atTop, Access T j (N L) (o L) ε)
    (h : ¬ (fun L => gammaEff (N L)) =O[atTop] (fun L => (size L)⁻¹)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun i => size (s i) * gammaEff (N (s i))) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ K B q : ℕ, 0 < K ∧
        ∀ᶠ i in atTop, Sampled K B q (N (s i)) (o (s i)) ε := by
  obtain ⟨s,hs,hg⟩ := diverging_count h
  refine ⟨s,hs,hg,?_⟩
  intro a ha ha'
  obtain ⟨K,B,q,A,hK,_,H⟩ := ReviewS8square.fixed_accuracy hd hσ T j ha ha'
  refine ⟨K,B,q,hK,?_⟩
  filter_upwards [hs.tendsto_atTop.eventually H,hs.tendsto_atTop.eventually (ho a ha ha'),
    hs.tendsto_atTop.eventually (eventually_ge_atTop 1),tendsto_atTop.mp hg A] with i hi h₁ h₂ h₃
  apply hi _ _ h₁
  change A * (size (s i))⁻¹ ≤ gammaEff (N (s i))
  rw [← div_eq_mul_inv,div_le_iff₀ (zero_lt_one.trans_le (size_ge_one h₂)),mul_comm]
  exact h₃

/-- A depolarizing channel with rate zero at every even L and 1/L at
every odd L. The rate tends to zero and satisfies every positive count
bound infinitely often, yet is not O(1/n). This separates scalar rate
conditions without asserting a computational lower bound. -/
theorem oscillating_counts :
    Tendsto (fun L => gammaEff (alternatingChannel L)) atTop (𝓝 0) ∧
    (∀ A : ℝ, 0 < A → ∃ᶠ L in atTop, size L * gammaEff (alternatingChannel L) < A) ∧
    ¬ (fun L => gammaEff (alternatingChannel L)) =O[atTop] (fun L => (size L)⁻¹) := by
  refine ⟨oscillating_rates.1,?_,?_⟩
  · intro A hA
    refine frequently_atTop.mpr fun m => ⟨2*m,by omega,?_⟩
    rw [alternating_effective,alternatingRate,if_pos (by omega),mul_zero]
    exact hA
  · intro h
    obtain ⟨A,hA⟩ := h.bound
    obtain ⟨m,hm⟩ := eventually_atTop.mp hA
    obtain ⟨k,hk⟩ := exists_nat_gt A
    let L := 2*(m+k)+1
    have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (by unfold L; omega)
    have hL : A < (L:ℝ) := hk.trans_le (Nat.cast_le.mpr (by unfold L; omega))
    have hb := hm L (by unfold L; omega)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,alternating_effective,alternatingRate,
      if_neg (by unfold L; omega),size,Nat.cast_mul,abs_of_pos (inv_pos.mpr hp),
      abs_of_pos (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity),
      ← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul] at hb
    exact not_le.mpr hL hb

end
end Paper.NewDiscussion
