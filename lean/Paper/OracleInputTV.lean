import Paper.BandFlags
import Paper.RoundingBridge
import Paper.OracleInputLaw

/-! Readout from two approximate thresholds, with no bias-accuracy requirement when the rate is zero. -/

set_option autoImplicit false
namespace Paper.OracleInput
open Finset FinalLayer
open Paper.Circuit Paper.LightCone Paper.Strip Paper.GatePrecision
open Paper.Sampler Paper.FinitePrecision Paper.IntegerQuery Paper.ReadoutSeeds
open Paper.ChannelsConcrete Paper.SpecialUnitary Paper.RoundingBridge
noncomputable section
variable {L d r : ℕ}

/-- Common mass controls TV, also when the common distribution has zero weight. -/
private lemma common_mass {X : Type} [Fintype X] {p q r : X → ℝ} (hp : ∑ x, p x = 1)
    (hq : ∑ x, q x = 1) (hr : ∀ x, r x ≤ p x ∧ r x ≤ q x) :
    tv p q ≤ 1 - ∑ x, r x := by
  have h : ∑ x, |p x - q x| ≤ ∑ x, (p x + q x - 2 * r x) := by
    apply sum_le_sum
    intro x _
    obtain ⟨h₁, h₂⟩ := hr x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hp, hq] at h
  unfold tv
  linarith

private lemma bernoulli (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    1 - a ^ n ≤ n * (1 - a) := by
  have h := one_add_mul_le_pow (show -2 ≤ a - 1 by linarith) n
  rw [show (1 : ℝ) + (a - 1) = a by ring] at h
  linarith

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma mask_sum (γ : ℝ) : ∑ S : Finset V, maskWeight γ S = 1 := by
  rw [← powerset_univ]
  exact mask_normalized γ

private theorem tv_comm {X : Type} [Fintype X] (p q : X → ℝ) : tv p q = tv q p := by
  unfold tv
  simp_rw [abs_sub_comm (p _) (q _)]

theorem mask_mean (γ : ℝ) :
    (∑ S : Finset V, maskWeight γ S * (S.card : ℝ)) = (Fintype.card V : ℝ) * γ := by
  have single (i : V) : (∑ S : Finset V, if i ∈ S then maskWeight γ S else 0) = γ := by
    simpa [BandFlags.flags, funext_iff] using
      BandFlags.maskWeight_flags γ (fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ => true)
  have count (S : Finset V) :
      maskWeight γ S * S.card = ∑ i, if i ∈ S then maskWeight γ S else 0 := by
    rw [← sum_filter, show univ.filter (fun i => i ∈ S) = S by ext; simp, sum_const,
      nsmul_eq_mul, mul_comm]
  simp_rw [count]
  rw [sum_comm]
  simp_rw [single]
  rw [sum_const, nsmul_eq_mul, card_univ]

/-- The two fill distributions overlap on mass at least (u + 1 - q)^|S|. -/
private theorem fill_tv {u q : ℝ} (hu : 0 ≤ u) (h : u ≤ q) (hq : q ≤ 1)
    (S : Finset V) (z : ↥(univ \ S) → Bool) :
    tv (fillKernel q S z) (fillKernel u S z) ≤ S.card * (q - u) := by
  let a := u + (1 - q)
  let t := u / a
  have ha : 0 ≤ a := by unfold a; linarith
  have ht : 0 ≤ t := div_nonneg hu ha
  have ht' : t ≤ 1 := by
    by_cases hz : a = 0
    · simp [t, hz]
    · exact (div_le_one (lt_of_le_of_ne ha (Ne.symm hz))).mpr (by unfold a; linarith)
  have he : a * t = u := by
    by_cases hz : a = 0
    · have : u = 0 := by unfold a at hz; linarith
      rw [hz, zero_mul, this]
    · exact mul_div_cancel₀ _ hz
  let r := fun x => a ^ S.card * fillKernel t S z x
  have hc (p : ℝ) (hp : u ≤ p) (hp' : p ≤ q) (x : V → Bool) : r x ≤ fillKernel p S z x := by
    unfold r fillKernel
    rw [mul_left_comm, ← prod_const, ← prod_mul_distrib]
    apply mul_le_mul_of_nonneg_left _ (by split <;> norm_num)
    refine prod_le_prod (fun v _ => mul_nonneg ha ?_) (fun v _ => ?_)
    · cases x v <;> simp [bit] <;> linarith
    · cases x v <;> simp only [bit, Bool.false_eq_true, ↓reduceIte, mul_sub, he, mul_one]
      · exact hp
      · unfold a; linarith
  have hs : ∑ x, r x = a ^ S.card := by
    unfold r
    rw [← mul_sum, (fillKernel_stochastic ht ht' S).2 z, mul_one]
  apply (common_mass ((fillKernel_stochastic (hu.trans h) hq S).2 z)
    ((fillKernel_stochastic hu (h.trans hq) S).2 z) fun x =>
      ⟨hc q h le_rfl x, hc u le_rfl h x⟩).trans
  rw [hs]
  apply (bernoulli S.card ha).trans
  rw [show 1 - a = q - u by unfold a; ring]


private theorem fill_tv_abs {u q : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (S : Finset V) (z : ↥(univ \ S) → Bool) :
    tv (fillKernel q S z) (fillKernel u S z) ≤ S.card * |q-u| := by
  rcases le_total u q with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact fill_tv hu h hq' S z
  · rw [tv_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact fill_tv hq h hu' S z

/-- The replacement coin is used only on lost sites. Its local error is
therefore multiplied by the exact rate, also at the endpoints. -/
theorem readout_tv (P : ∀ T : Finset (Site L), (↥T → Bool) → ℝ)
    (hn : ∀ T z, 0 ≤ P T z) (hs : ∀ T, ∑ z, P T z = 1)
    {γ g q u : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    tv (fill γ q P) (fill g u P) ≤ (↑(L*L) : ℝ) * (|γ-g| + γ * |q-u|) := by
  let K := fun p (S : Finset (Site L)) => push (P (univ \ S)) (fillKernel p S)
  have hfill (S : Finset (Site L)) :
      tv (K q S) (K u S) ≤ (S.card : ℝ) * |q-u| := by
    apply (tv_mix (hn (univ \ S)) (fillKernel q S) (fillKernel u S)).trans
    apply (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (fill_tv_abs hu hu' hq hq' S z)
      (hn _ z)).trans
    rw [← sum_mul, hs, one_mul]
  have hgn (S : Finset (Site L)) : 0 ≤ maskWeight γ S :=
    mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _)
  apply (tv_triangle _ (fill γ u P) _).trans
  rw [mul_add, add_comm ((↑(L*L) : ℝ) * |γ-g|)]
  apply add_le_add
  · apply (tv_mix hgn (K q) (K u)).trans
    apply (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hfill S) (hgn S)).trans
    simp only [← mul_assoc, ← sum_mul, mask_mean, show Fintype.card (Site L) = L*L by simp [Site]]
    exact le_rfl
  · rcases le_total g γ with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      simpa only [sub_self, add_zero] using
        Readout.readout_tv P hn hs hg h hγ' hu le_rfl hu'
    · rw [tv_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      simpa only [sub_self, add_zero] using
        Readout.readout_tv P hn hs hγ h hg' hu le_rfl hu'

/-- A probability of losing and writing zero can be used in place of an
estimate of the conditional bias. No division by the true rate occurs. -/
theorem bias_from_mass {γ q g u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |γ-g| + γ * |q-u| ≤ 2 * |γ-g| + |γ*q-g*u| := by
  have h := abs_sub_le (γ*q) (g*u) (γ*u)
  rw [← mul_sub, abs_mul, abs_of_nonneg hγ, ← sub_mul, abs_mul, abs_of_nonneg hu,
    abs_sub_comm g γ] at h
  linarith [mul_le_of_le_one_right (abs_nonneg (γ-g)) hu']

variable {b g u : ℕ} {U : Gates L d} {ls : Table L}

/-- Fixed mask, arbitrary valid oracle, counted law of the actual retained
seed. The right side is independent of the approximation choices. -/
theorem retained_tv (h : Accurate U (precision L d (L*L+b)) ls)
    (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist (circuitBorn L d U) T) ((rule ls b).law T w) ≤
      tv (marginalDist (circuitBorn L d U) T) (rowSampler (circuitBorn L d U) T w)
        + ↑(L*L) * (2 / (2 : ℝ)^b) := by
  apply (tv_of_accuracy (circuitBorn_nonneg L d U) (circuitBorn_sum L d U)
    (rule_accuracy h b) T w).trans
  rw [pow_add, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (2 : ℝ)^(L*L) ≠ 0),
    ← add_div, one_add_one_eq_two]

theorem fraction_le (hg : g ≤ 2^b) : (g : ℝ) / 2^b ≤ 1 :=
  (div_le_one (by positivity : (0 : ℝ) < 2^b)).mpr (by exact_mod_cast hg)

theorem retained_tv_average (h : Accurate U (precision L d (L*L+b)) ls)
    (w : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    (∑ S : Finset (Site L), maskWeight γ S *
      tv (marginalDist (circuitBorn L d U) (univ \ S)) ((rule ls b).law (univ \ S) w)) ≤
      retainedTV L d w γ U + ↑(L*L) * (2 / (2 : ℝ)^b) := by
  apply (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (retained_tv h (univ \ S) w)
    (show 0 ≤ maskWeight γ S from
      mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))).trans
  simp_rw [mul_add]
  rw [sum_add_distrib, ← sum_mul, mask_sum, one_mul]
  exact le_rfl

/-- Pointwise bound for the full string. The exact law uses the exact mask
rate and the unchanged retained circuit. This comparison therefore commutes
with a Haar transfer of the ideal retained error. -/
theorem pointwise (h : Accurate U (precision L d (L*L+b)) ls)
    (w : ℕ) {γ q : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) :
    tv (fill γ q (marginalDist (circuitBorn L d U))) (law ls w b g u) ≤
      retainedTV L d w γ U +
        ↑(L*L) * (2 / (2 : ℝ)^b + (|γ - g / (2 : ℝ)^b| + γ * |q - u / (2 : ℝ)^b|)) := by
  let P := fun T => (rule ls b).law T w
  have hQ : tv (fill γ q (marginalDist (circuitBorn L d U))) (fill γ q P) ≤
      retainedTV L d w γ U + ↑(L*L) * (2 / (2 : ℝ)^b) := by
    apply (tv_readout (w := fun S : Finset (Site L) => maskWeight γ S)
      (fun _ => mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))
      (fun S => marginalDist (circuitBorn L d U) (univ \ S))
      (fun S => P (univ \ S)) _ (fillKernel_stochastic hq hq')).trans
    exact retained_tv_average h w hγ hγ'
  rw [simulate_law ls w hg hu, mul_add, ← add_assoc]
  apply (tv_triangle _ (fill γ q P) _).trans
  exact add_le_add hQ (readout_tv P (fun T => WindowRule.law_nonneg _ T w)
    (fun T => WindowRule.law_sum_one _ T w) hγ hγ' hq hq'
    (by positivity) (fraction_le hg) (by positivity) (fraction_le hu))

/-- Same statement in terms of the joint zero replacement probability. -/
theorem pointwise_mass (h : Accurate U (precision L d (L*L+b)) ls)
    (w : ℕ) {γ q : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hg : g ≤ 2^b) (hu : u ≤ 2^b) :
    tv (fill γ q (marginalDist (circuitBorn L d U))) (law ls w b g u) ≤
      retainedTV L d w γ U +
        ↑(L*L) * (2 / (2 : ℝ)^b +
          (2 * |γ - g / (2 : ℝ)^b| + |γ*q - (g / (2 : ℝ)^b) * (u / (2 : ℝ)^b)|)) :=
  (pointwise h w hγ hγ' hq hq' hg hu).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (bias_from_mass hγ (by positivity) (fraction_le hu))) (by positivity)))

end

/-- A signed answer for a mask or replacement threshold may cross either
endpoint. Clipping is implemented before storing it on the b-bit grid. -/
def clip (b : ℕ) (a : ℤ) : ℕ := min a.toNat (2^b)

theorem clip_le (b : ℕ) (a : ℤ) : clip b a ≤ 2^b := min_le_right _ _

theorem clip_error {p ε : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {b : ℕ} {a : ℤ}
    (ha : |p - (a : ℝ) / 2^b| ≤ ε) :
    |p - clip b a / (2 : ℝ)^b| ≤ ε := by
  have hd : (0 : ℝ) < 2^b := by positivity
  rcases le_or_gt a 0 with h | h
  · have hz : clip b a = 0 := by simp [clip, Int.toNat_of_nonpos h]
    have hneg : (a : ℝ) / 2^b ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hd.le
    rw [hz, Nat.cast_zero, zero_div, sub_zero, abs_of_nonneg hp]
    linarith [(abs_le.mp ha).2]
  have hc : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h.le
  unfold clip
  rcases le_total a.toNat (2 ^ b) with hle | hge
  · rw [min_eq_left hle, hc]
    exact ha
  · have hbig : 1 ≤ (a : ℝ) / 2^b := by
      rw [le_div_iff₀ hd, one_mul, ← hc]
      exact_mod_cast hge
    rw [min_eq_right hge, Nat.cast_pow, Nat.cast_ofNat, div_self hd.ne',
      abs_of_nonpos (sub_nonpos.mpr hp')]
    linarith [(abs_le.mp ha).1]


theorem fair_coin {b : ℕ} (hb : 0 < b) :
    (↑(2^b / 2 : ℕ) : ℝ) / 2^b = 1/2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [pow_succ, Nat.mul_div_cancel _ (by decide), Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  field_simp

/-- Depolarization needs only one real-valued scalar approximation.
The filler is exactly fair for every positive number of random bits. -/
theorem pointwise_fair {L d b : ℕ} {U : Gates L d} {ls : Table L}
    (h : Accurate U (precision L d (L*L+b)) ls) (w : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hb : 0 < b)
    {a : ℤ} (ha : |γ - (a : ℝ) / 2^b| ≤ 1 / 2^b) :
    tv (fill γ (1/2) (marginalDist (circuitBorn L d U))) (law ls w b (clip b a) (2^b / 2)) ≤
      retainedTV L d w γ U + ↑(L*L) * (3 / (2 : ℝ)^b) := by
  apply (pointwise h w hγ hγ' (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    (clip_le b a) (Nat.div_le_self _ 2)).trans
  rw [fair_coin hb, sub_self, abs_zero, mul_zero, add_zero]
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (by positivity))
  apply (add_le_add le_rfl (clip_error hγ hγ' ha)).trans
  rw [← add_div, show (2 : ℝ) + 1 = 3 by norm_num]

end Paper.OracleInput
