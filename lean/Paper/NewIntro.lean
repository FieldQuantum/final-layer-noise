import Paper.ReviewS8squareComparison

/-!
# Accuracy quantifiers in the arXiv abstract and Table I

For a target whose reciprocal is at most A n^k, a coefficient Z (k+1)
suffices once n is at least 2 A. The depth fixes Z and the program
parameter K. No uniform bound on k is assumed in choosing Z or K.
The reciprocal accuracy ceiling is supplied to the sampler as in S1.
-/

set_option autoImplicit false
namespace Paper.NewIntro
open Real Filter
open Paper.Circuit Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
open Paper.ReviewS8square (Queries Access Sampled)
open Paper.CyclePrecision (Sufficient)
noncomputable section

variable {d n k : ℕ} {Z A ε γ : ℝ}

/-- The logarithmic threshold works simultaneously for all accuracies
in the indicated range, including targets that vary with lattice size. -/
theorem loss_threshold (hZ : 0 < Z) (hn : 1 ≤ n) (hA : 2*A ≤ n)
    (he : 0 < ε) (hi : 1/ε ≤ A*(n:ℝ)^k)
    (hr : Z * ((k:ℝ)+1) * (log n / n) ≤ γ) :
    1/ε ≤ (n:ℝ)^(k+1) ∧ Sufficient Z n γ ε := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ht : 2/ε ≤ (n:ℝ)^(k+1) := calc
    2/ε = 2*(1/ε) := by ring
    _ ≤ 2*(A*(n:ℝ)^k) := mul_le_mul_of_nonneg_left hi (by norm_num)
    _ = (2*A)*(n:ℝ)^k := by ring
    _ ≤ (n:ℝ)*(n:ℝ)^k := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = (n:ℝ)^(k+1) := (pow_succ' _ _).symm
  refine ⟨(div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) he.le).trans ht,Or.inl ?_⟩
  have hl := log_le_log (by positivity) ht
  rw [log_pow,Nat.cast_add,Nat.cast_one] at hl
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm γ,mul_assoc Z] at hr
  exact (mul_le_mul_of_nonneg_left hl hZ.le).trans hr

/-- One sampler for every cyclic schedule and every reciprocal-polynomial
target. The degree of the runtime bound can depend on the degree k and on
the cost class of the dyadic replies. The leading multiplier A affects
only the size from which the bound applies.
-/
theorem inverse_polynomial (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j k : ℕ, ∃ b q : ℕ, ∀ A : ℝ, 0 < A →
    ∀ᶠ L : ℕ in atTop, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (N : QubitChannel) (o : Queries σ L d) (ε : ℝ),
      let n := (↑(L*L):ℝ)
      0 < ε → ε ≤ 1 → 1/ε ≤ A*n^k → Access T j N o ε →
      Z * ((k:ℝ)+1) * (log n / n) ≤ gammaEff N → Sampled K b q N o ε := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Article.readout hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro T j k
  obtain ⟨B,r,hp⟩ := EffectSampler.Service.polynomial d K T j (by omega)
  obtain ⟨b,q,hb⟩ := ReviewS8square.resource_bound B r (k+1) (Nat.succ_pos _)
  refine ⟨b,q,?_⟩
  intro A _
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ⌈2*A⌉₊] with L hL hL'
  rintro σ hσ N o ε n he he' hi ⟨ho,hs,a,ha⟩ hg
  have hA : 2*A ≤ (↑(L*L):ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (hL'.trans (Nat.le_mul_of_pos_right L hL)))
  obtain ⟨hm,hr⟩ := loss_threshold hZ (Nat.mul_pos hL hL) hA he hi hg
  obtain ⟨hrand,htime⟩ := hb (L*L) ε (Nat.mul_pos hL hL) he he' hm
  letI : Nonempty (Site L) := ⟨(⟨0,hL⟩,⟨0,hL⟩)⟩
  obtain ⟨_,hmean⟩ := (H hσ).2.2.service_expected hL he he'
    (CyclePrecision.inverse_parameter he he').1 (M := fun _ => N)
    (by rw [Article.homogeneous]; exact hr) ho ha hs
  refine ⟨OracleInput.seed_size _ _,hrand,?_,?_⟩
  · intro S s
    have ht := Nat.cast_le (α := ℝ) |>.mpr (hp σ hσ L ⌈1/ε⌉₊ hL _ _ _ (hs S) s)
    push_cast at ht htime
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    refine ht.trans (le_trans ?_ htime)
    have hi' := (CyclePrecision.inverse_parameter he he').2
    gcongr
  · simpa only [EffectSampler.target, hybridNoisyBorn_const] using hmean

/-- A fixed coefficient c of log(n)/n cannot satisfy either S1
sufficient test for every inverse exponent a. This is a statement
about the tests alone, with no computational hardness assertion. -/
theorem coefficient_limit {c a : ℝ} (hn : 1 < n)
    (hZ : 0 < Z) (ha : c < Z*a) :
    ¬ Sufficient Z n (c * (log n / n)) ((n:ℝ)^(-a)) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := zero_lt_one.trans hn'
  have hlog := log_pos hn'
  have hlt := mul_lt_mul_of_pos_right ha hlog
  rintro (h|h)
  · rw [log_div (by norm_num) (by positivity),log_rpow hp,
      mul_left_comm (n:ℝ),mul_div_cancel₀ _ hp.ne'] at h
    linarith [mul_pos hZ (log_pos (by norm_num : (1:ℝ) < 2))]
  · rw [log_div hp.ne' (by positivity),log_rpow hp,← mul_div_assoc c,
      div_le_div_iff_of_pos_right hp] at h
    linarith [mul_pos hZ hlog]

/-- The obstruction to a target-independent leading coefficient already
occurs for physical rates and integer inverse powers on all large grids. -/
theorem valid_rates {c : ℝ} (hZ : 0 < Z) (hc : 0 < c) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ L : ℕ in atTop,
      let n := L*L
      let γ := c * (log n / n)
      let ε := 1 / (n:ℝ)^k
      0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ ¬ Sufficient Z n γ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (c/Z)
  have ha : c < Z*(k:ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hZ).mp hk
  have hk' : 0 < k := Nat.cast_pos.mp ((div_pos hc hZ).trans hk)
  refine ⟨k,hk',?_⟩
  filter_upwards [eventually_ge_atTop 2,ReviewS8square.rate_at_size hc.le] with L hL hγ
  intro n γ ε
  have hn : 1 < n := by unfold n; nlinarith
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := zero_lt_one.trans hn'
  have hγ' : (SquareFar.admissibleRate c n : ℝ) = γ := hγ
  refine ⟨mul_pos hc (div_pos (log_pos hn') hp),hγ' ▸ (SquareFar.admissibleRate c n).property.2,
    by unfold ε; positivity,(div_le_one (by positivity : (0:ℝ) < (n:ℝ)^k)).mpr (one_le_pow₀ hn'.le),?_⟩
  · have h := coefficient_limit hn hZ ha
    rw [rpow_neg hp.le,rpow_natCast,← one_div] at h
    exact h

end
end Paper.NewIntro
