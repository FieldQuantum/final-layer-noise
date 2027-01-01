import Paper.ReviewS8square

/-!
# Which inverse powers does a logarithmic loss count buy?

The first sufficient condition in S1 gives a threshold with slope
proportional to the requested exponent. In particular every positive
coefficient of log n buys some inverse power. The exponent can be
chosen to be the reciprocal of an integer fixed before the size.
-/

set_option autoImplicit false
namespace Paper.RouteQuantifiers

/-- Integer search for the first m with n ≤ m^r, on n,r ≥ 1. -/
def rootParameter (n r : ℕ) : ℕ :=
  Nat.findGreatest (fun k => k^r < n) n + 1

open Real Filter Asymptotics
open Paper.DepthGeometry (Cyclic)
open Paper.ChannelsConcrete (QubitChannel gammaEff)
open Paper.ReviewS8square (Queries Access Sampled)
noncomputable section

variable {σ : ℕ → Fin 4} {d L k n r : ℕ} {c Z : ℝ}

def size (L : ℕ) : ℝ := ↑(L*L)
def logScale (L : ℕ) : ℝ := log (size L) / size L
def rootError (r L : ℕ) : ℝ := size L ^ (-(r:ℝ)⁻¹)

/-- No table of accuracy parameters is needed as a function of size
for a positive integral exponent. -/
theorem integer_parameter (n k : ℕ) :
    ⌈1 / (n:ℝ) ^ (-(k:ℝ))⌉₊ = n^k := by
  rw [rpow_neg (Nat.cast_nonneg _),one_div,inv_inv,rpow_natCast,
    ← Nat.cast_pow,Nat.ceil_natCast]

/-- The reciprocal exponent case also has an integer-only parameter.
The sampler's complexity model receives m as an input. -/
theorem root_parameter (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ⌈1 / (n:ℝ) ^ (-(r:ℝ)⁻¹)⌉₊ = rootParameter n r ∧
    rootParameter n r ≤ n := by
  let t := Nat.findGreatest (fun k => k^r < n) n
  have hr' : r ≠ 0 := by omega
  have ht : t^r < n := Nat.findGreatest_spec (P := fun k => k^r < n)
    (Nat.zero_le _) (by simpa [zero_pow hr'] using hn)
  have hb : t+1 ≤ n := by
    have hu : t ≤ t^r := by
      by_cases hz : t = 0
      · exact hz ▸ Nat.zero_le _
      exact (pow_one t).symm.le.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) hr)
    exact hu.trans_lt ht
  have hu : n ≤ (t+1)^r := le_of_not_gt (Nat.findGreatest_is_greatest
    (P := fun k => k^r < n) (Nat.lt_succ_self _) hb)
  rw [rpow_neg (Nat.cast_nonneg _),one_div,inv_inv]
  change ⌈(n:ℝ)^((r:ℝ)⁻¹)⌉₊ = t+1 ∧ t+1 ≤ n
  refine ⟨le_antisymm (Nat.ceil_le.mpr ?_) (Nat.lt_ceil.mpr ?_),hb⟩
  · rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hr',
      rpow_inv_natCast_pow (Nat.cast_nonneg _) hr']
    exact_mod_cast hu
  · rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) hr',
      rpow_inv_natCast_pow (Nat.cast_nonneg _) hr']
    exact_mod_cast ht

theorem size_ge_one (hL : 1 ≤ L) : 1 ≤ size L := by
  unfold size
  exact_mod_cast Nat.mul_pos hL hL

theorem log_size_atTop : Tendsto (fun L => log (size L)) atTop atTop := by
  have hs : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using (tendsto_pow_atTop (by decide : 2 ≠ 0) :
      Tendsto (fun L : ℕ => L^2) atTop atTop)
  exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hs)

/-- The same polynomial bounds charged time and random bits for every
exponent in the indicated interval. The first branch of S1 is used. -/
theorem power_threshold (hd : 550 ≤ d) (hσ : Cyclic σ) (T j : ℕ) (hk : 1 ≤ k) :
    ∃ (K B q : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ (L : ℕ) (N : QubitChannel) (o : Queries σ L d) (a : ℝ),
    1 ≤ L → 0 < a → a ≤ k → Access T j N o (size L ^ (-a)) →
    Z * (log 2 + a * log (size L)) ≤ size L * gammaEff N →
    Sampled K B q N o (size L ^ (-a)) := by
  obtain ⟨K,B,q,R,hK,hR,H⟩ := ReviewS8square.polynomial hd hσ T j k hk
  refine ⟨K,B,q,R,hK,hR,?_⟩
  intro L N o a hL ha hak ho hg
  have hn := size_ge_one hL
  have hn' := zero_lt_one.trans_le hn
  have hi : 1 / size L ^ (-a) ≤ size L ^ k := by
    rw [rpow_neg hn'.le,one_div,inv_inv,← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hn hak
  apply H L N o (size L ^ (-a)) hL (by positivity)
    (rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr ha.le)) hi ho
  left
  rw [log_div (by norm_num) (by positivity),log_rpow hn',neg_mul,sub_neg_eq_add]
  exact hg

/-- The integer r is chosen once for the coefficient c. The additive
log 2 is absorbed only after passing to sufficiently large sizes. -/
theorem choose_exponent (hZ : 0 < Z) (hc : 0 < c) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ᶠ L in atTop,
      Z * (log 2 + (r:ℝ)⁻¹ * log (size L)) ≤ c * log (size L) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (2 * Z / c)
  have hp : (0:ℝ) < r := lt_trans (by positivity) hr
  have hq : Z * (r:ℝ)⁻¹ ≤ c/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp]
    linarith [(div_lt_iff₀ hc).mp hr]
  refine ⟨r,Nat.cast_pos.mp hp,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_atTop.mp (log_size_atTop.const_mul_atTop (half_pos hc)) (Z * log 2)]
    with L hL h
  have hh := mul_le_mul_of_nonneg_right hq (log_nonneg (size_ge_one hL))
  linarith

/-- Any fixed positive lower coefficient in the table's Ω(log n/n)
condition suffices for *some* inverse power. K and the polynomial
are fixed even before this coefficient. -/
theorem any_coefficient (hd : 550 ≤ d) (hσ : Cyclic σ) (T j : ℕ) :
    ∃ K B q : ℕ, 0 < K ∧ ∀ c : ℝ, 0 < c → ∃ r : ℕ, 1 ≤ r ∧
      ∀ᶠ L in atTop, ∀ (N : QubitChannel) (o : Queries σ L d),
        Access T j N o (rootError r L) → c * logScale L ≤ gammaEff N →
        Sampled K B q N o (rootError r L) := by
  obtain ⟨K,B,q,R,hK,hR,H⟩ := power_threshold hd hσ T j (k := 1) le_rfl
  refine ⟨K,B,q,hK,?_⟩
  intro b hb
  obtain ⟨r,hr,h⟩ := choose_exponent hR hb
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_ge_atTop 1,h] with L hL ht
  intro N o ho hg
  have hn := zero_lt_one.trans_le (size_ge_one hL)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  apply H L N o (r:ℝ)⁻¹ hL (by positivity)
    (by rw [Nat.cast_one]; exact inv_le_one_of_one_le₀ hr') ho
  rw [logScale,← mul_div_assoc,div_le_iff₀ hn,mul_comm (gammaEff N)] at hg
  exact ht.trans hg

end
end Paper.RouteQuantifiers
