import Paper.Consequences

/-! Readout with finite precision in the mask and fill probabilities as well as
the conditional draws. All three choices now have dyadic probabilities. -/
set_option autoImplicit false
namespace Paper.Readout
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.Sampler Paper.ChannelsConcrete Paper.GatePrecision
open Paper.FinitePrecision Paper.IntegerQuery Paper.AdaptiveWindow Paper.Consequences
noncomputable section

variable {L d : ℕ}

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

theorem mask_tv {g γ : ℝ} (hg : 0 ≤ g) (h : g ≤ γ) (hγ : γ ≤ 1) :
    tv (maskWeight (I := V) γ) (maskWeight g) ≤ Fintype.card V * (γ - g) := by
  let r := fun S : Finset V => g ^ S.card * (1 - γ) ^ (univ \ S).card
  have he : ∑ S, r S = (g + (1 - γ)) ^ Fintype.card V := by
    rw [← powerset_univ]
    simpa [r] using (prod_add (fun _ : V => g) (fun _ => 1 - γ) univ).symm
  have hc (S : Finset V) : r S ≤ maskWeight γ S ∧ r S ≤ maskWeight g S := by
    have h₀ := sub_nonneg.mpr hγ
    exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg h _) (pow_nonneg h₀ _),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ (sub_le_sub_left h _) _) (pow_nonneg hg _)⟩
  apply (common_mass (mask_sum γ) (mask_sum g) hc).trans
  rw [he, ← show 1 - (g + (1 - γ)) = γ - g by ring]
  exact bernoulli _ (by linarith)

/-- The two fill distributions overlap on mass at least (u + 1 - q)^|S|. -/
theorem fill_tv {u q : ℝ} (hu : 0 ≤ u) (h : u ≤ q) (hq : q ≤ 1)
    (S : Finset V) (z : ↥(univ \ S) → Bool) :
    tv (fillKernel q S z) (fillKernel u S z) ≤ Fintype.card V * (q - u) := by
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
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) (sub_nonneg.mpr h)

/-- The mask-dependent retained distribution may be arbitrary. The mask coupling
uses a common kernel for the two rates, including at masks of zero mass. -/
theorem readout_tv (law : ∀ T : Finset (Site L), (↥T → Bool) → ℝ)
    (hn : ∀ T z, 0 ≤ law T z) (hs : ∀ T, ∑ z, law T z = 1)
    {γ g q u : ℝ} (hg : 0 ≤ g) (h : g ≤ γ) (hγ : γ ≤ 1)
    (hu : 0 ≤ u) (huq : u ≤ q) (hq : q ≤ 1) :
    tv (fill γ q law) (fill g u law) ≤ (↑(L*L) : ℝ) * ((γ - g) + (q - u)) := by
  let K := fun p (S : Finset (Site L)) => push (law (univ \ S)) (fillKernel p S)
  have hk : Stochastic (K q) := by
    constructor
    · intro S x
      exact sum_nonneg fun z _ =>
        mul_nonneg (hn _ z) ((fillKernel_stochastic (hu.trans huq) hq S).1 z x)
    · intro S
      unfold K push
      rw [sum_comm]
      simp_rw [← mul_sum, (fillKernel_stochastic (hu.trans huq) hq S).2, mul_one, hs]
  have hfill (S : Finset (Site L)) :
      tv (K q S) (K u S) ≤ Fintype.card (Site L) * (q - u) := by
    apply (tv_mix (hn (univ \ S)) (fillKernel q S) (fillKernel u S)).trans
    apply (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (fill_tv hu huq hq S z)
      (hn _ z)).trans
    rw [← sum_mul, hs, one_mul]
  have hgn (S : Finset (Site L)) : 0 ≤ maskWeight g S :=
    mul_nonneg (pow_nonneg hg _) (pow_nonneg (sub_nonneg.mpr (h.trans hγ)) _)
  apply (tv_triangle _ (fill g q law) _).trans
  rw [← show Fintype.card (Site L) = L * L by simp [Site], mul_add]
  apply add_le_add ((tv_push _ _ hk).trans (mask_tv hg h hγ))
  apply (tv_mix hgn (K q) (K u)).trans
  apply (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hfill S) (hgn S)).trans
  rw [← sum_mul, mask_sum, one_mul]

def channel (N : QubitChannel) (w b : ℕ) (U : Gates L d) : (Site L → Bool) → ℝ :=
  fill (down b (gammaEff N)) (down b (fillBias N))
    (seedLaw (rotated N U) w (L * L + b) b)

theorem readout_rounding (N : QubitChannel) (w b : ℕ) (U : Gates L d) :
    tv (dyadicChannel N w b U) (channel N w b U) ≤
      (↑(L*L) : ℝ) * (1 / 2 ^ b + 1 / 2 ^ b) := by
  obtain ⟨hl, hlh, hh⟩ := lam_bounds N
  obtain ⟨hγ, hγ', hq, hq', _⟩ := rate_bounds hl hlh hh
  obtain ⟨hg, hg', eg⟩ := down_bounds b hγ
  obtain ⟨hu, hu', eu⟩ := down_bounds b hq
  apply (readout_tv (seedLaw (rotated N U) w (L * L + b) b)
    (fun T z => by rw [seedLaw_eq]; exact WindowRule.law_nonneg _ _ _ _)
    (fun T => by rw [seedLaw_eq]; exact WindowRule.law_sum_one _ _ _)
    hg hg' hγ' hu hu' hq').trans
  exact mul_le_mul_of_nonneg_left (add_le_add (le_trans (le_abs_self _) eg)
    (le_trans (le_abs_self _) eu)) (by positivity)

/-- Each rounded probability is realized by a strict threshold on a uniform word. -/
theorem coin (b : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ k : ℕ, k ≤ 2^b ∧ down b x =
      ((univ.filter fun i : Fin (2^b) => i.val < k).card : ℝ) / 2^b := by
  let k := ⌊x * 2 ^ b⌋₊
  have hk : k ≤ 2 ^ b := by
    have h : (k : ℝ) ≤ 2 ^ b :=
      (Nat.floor_le (mul_nonneg hx (by positivity))).trans
        (mul_le_of_le_one_left (by positivity) hx')
    exact_mod_cast h
  exact ⟨k, hk, by rw [word_count hk]; rfl⟩

def error (L d : ℕ) (N : QubitChannel) (w b : ℕ) (U : Gates L d) : ℝ :=
  tv (noisyBorn N (circuitState L d U)) (channel N w b U)

theorem measurable_error (N : QubitChannel) (w b : ℕ) : Measurable (error L d N w b) := by
  have hm : Measurable (rotated (L := L) (d := d) N) := by
    unfold Paper.FinitePrecision.rotated
    by_cases h : 2 ≤ L ∧ 2 ≤ d
    · simp only [dif_pos h]
      exact measurable_pi_lambda _ fun k => (measurable_pi_apply k).const_mul _
    · simp only [dif_neg h]
      exact measurable_id
  have hn (x : Site L → Bool) : Measurable (fun U => noisyBorn N (circuitState L d U) x) := by
    unfold noisyBorn
    exact Complex.continuous_re.measurable.comp
      (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
        ((Complex.continuous_conj.measurable.comp (continuous_circuitState L d a).measurable).mul
          measurable_const).mul (continuous_circuitState L d c).measurable)
  have hc (x : Site L → Bool) : Measurable (fun U : Gates L d => channel N w b U x) := by
    unfold channel fill push
    refine Finset.measurable_sum _ fun S _ => measurable_const.mul
      (Finset.measurable_sum _ fun z _ => Measurable.mul ?_ measurable_const)
    simp only [seedLaw_eq]
    exact (measurable_rule _ _ _ _ _).comp hm
  exact (Finset.measurable_sum _ fun x _ =>
    continuous_abs.measurable.comp ((hn x).sub (hc x))).div measurable_const

theorem readout_budget {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    let b := coinBits n η
    (n : ℝ) * (1 / 2 ^ b + 1 / 2 ^ b) ≤ η / 2 := by
  intro b
  have he : (2 : ℝ) ^ n * (1 / 2 ^ (n+b)) = 1 / 2 ^ b := by
    rw [pow_add, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
  have hh := dyadic_budget hn hη
  change (n : ℝ) * ((2 : ℝ) ^ n * (1 / 2 ^ (n+b)) + 1 / 2 ^ b) ≤ η / 2 at hh
  rwa [he] at hh

theorem finite_channel {K : ℝ} (hd : 2 ≤ d) (h : RoundedGuarantee d K)
    (N : QubitChannel) (hL : 2 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : K * log (↑(L * L) / (ε / 2)) ≤ ↑(L * L) * gammaEff N) :
    let w := window L (K * log (↑(L * L) / (ε / 2)))
    let b := coinBits (L * L) (ε / 2)
    let μ := circuitHaar (Fin (circuitEdges L d).length)
    Integrable (error L d N w b) μ ∧ (∫ U, error L d N w b U ∂μ) ≤ ε := by
  intro w b μ
  let f := fun U : Gates L d =>
    tv (noisyBorn N (circuitState L d U)) (dyadicChannel N w b U)
  obtain ⟨hi, hi'⟩ := dyadic_channel hd h N hL (half_pos hε) (by linarith) hr
  have hb : (↑(L*L) : ℝ) * (1 / 2 ^ b + 1 / 2 ^ b) ≤ ε / 2 := by
    exact (readout_budget (show 0 < L*L by nlinarith) (half_pos hε)).trans (by linarith)
  have he (U : Gates L d) : error L d N w b U ≤ f U + ε / 2 :=
    (tv_triangle _ (dyadicChannel N w b U) _).trans
      (add_le_add le_rfl ((readout_rounding N w b U).trans hb))
  have hI : Integrable (fun U => f U + ε / 2) μ := hi.add (integrable_const _)
  have hJ : Integrable (error L d N w b) μ := by
    apply hI.mono' (measurable_error N w b).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun U => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ error L d N w b U from
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))]
    exact he U
  refine ⟨hJ, (integral_mono hJ hI he).trans ?_⟩
  have hf : Integrable f μ := hi
  rw [integral_add hf (integrable_const (ε / 2))]
  have hc : (∫ _ : Gates L d, ε / 2 ∂μ) = ε / 2 := by unfold μ; simp
  rw [hc]
  exact (add_le_add hi' le_rfl).trans (by linarith)

/-- All retained draws, mask rates and fill biases rounded. The input model
still provides the encoded rotated gates and the two rounded scalar parameters. -/
theorem finite_nonunital :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (N : QubitChannel), applyChannel N 1 ≠ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let w := ⌈K * log (↑(L * L) / (ε / 2))⌉₊
          let b := coinBits (L * L) (ε / 2)
          let μ := circuitHaar (Fin (circuitEdges L d).length)
          1 ≤ w ∧ w ≤ L / 4 ∧ Integrable (error L d N w b) μ ∧
            (∫ U, error L d N w b U ∂μ) ≤ ε := by
  obtain ⟨d₀, h16, h⟩ := concrete_dyadic_retained
  refine ⟨d₀, h16, fun d hd => ?_⟩
  obtain ⟨K, hK, hr⟩ := h d hd
  refine ⟨K, hK, fun N hN ε hε hε' => ?_⟩
  obtain ⟨L₀, hL⟩ := feasible_windows hK (nonunital_gammaEff_pos N hN) (half_pos hε) (by linarith)
  refine ⟨L₀, ?_⟩
  intro L hge w b μ
  obtain ⟨h2, hlo, hhi, hg⟩ := hL L hge
  refine ⟨hlo, hhi, ?_⟩
  simpa only [window, if_pos hhi] using finite_channel (by omega : 2 ≤ d) hr N h2 hε hε' hg

end
end Paper.Readout
