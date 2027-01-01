import Paper.ArxivResults
import Paper.RouteQuantifiers

/-!
# The two rates in the arXiv abstract for the finite direct program

The error is TV of the law over all tapes, averaged over Haar gates. The
price is a separate pointwise assertion, including the accuracy scan.
For an inverse power a, the leading coefficient of log n may depend on a.
The converse below concerns the two sufficient tests in S1 only.
-/
set_option autoImplicit false
namespace Paper.ReleaseRates
open Real Filter MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision Paper.NewBranch
open Paper.OracleInput (randomBits request digitFactor)
open Paper.AccuracyInput (Represents first_exists)
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.RouteQuantifiers (size size_ge_one log_size_atTop)
open Paper.RouteCostModel (Call)
variable {σ : ℕ → Fin 4} {d K T j L M p : ℕ} {γ ε Z P a c A : ℝ}

/-- An admissible table need only be measurable through its numerical
fields. The integer prices and padding may vary arbitrarily. -/
theorem measurable (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    {z : Ensemble σ L d → Batch σ L d} (hz : Regular z)
    (hs : ∀ X, Accept (embed X) γ M T j (z X)) (K : ℕ) :
    Measurable (fun X => discrepancy h₀ h₁ K M X (z X)) := by
  let o := fun X => extend M γ X (z X)
  have ho (X) : (o X).Model (embed X) γ (max T 16) (max j 1) :=
    extend_model ((hs X).widen (le_max_left _ _) (le_max_left _ _))
      h₀ h₁ (le_max_right _ _) (le_max_right _ _)
  have hf (s : Tape L M) : Measurable (fun X => (sample K M (z X) s).1) := by
    simp only [fun X => sample_extend K M γ X (z X)]
    exact NewSampler.draw_measurable h₀ h₁ (extend_regular hz M γ) ho K M s
  exact RouteBudget.tv_measurable (target_measurable h₀ h₁) (NewBlend.measurable_empirical hf)

/-- Bounds on both tails of the *circuit* experiment. The sampler's
internal coins have already been averaged into its output law. -/
def Risk {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (ε : ℝ) : Prop :=
  Measurable f ∧ Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ε ∧
  ∀ t : ℝ, 0 < t → μ.real {x | t < f x} ≤ ε / t ∧ 1 - ε / t ≤ μ.real {x | f x ≤ t}

theorem of_mean {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable f μ) (hm : (∫ x, f x ∂μ) ≤ ε) : Risk μ f ε := by
  refine ⟨hf,hi,hm,?_⟩
  intro t ht
  have h : μ.real {x | t < f x} ≤ ε / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (measureReal_mono (μ := μ) (show {x | t < f x} ⊆ {x | t ≤ f x}
        from fun x hx => (show t < f x from hx).le)) ht.le).trans
      ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hn) hi t).trans hm)
  have hg := measureReal_add_measureReal_compl (μ := μ)
    (measurableSet_le hf (measurable_const (a := t)))
  simp only [Set.compl_setOf,not_le,measureReal_univ_eq_one] at hg
  exact ⟨h, by linarith⟩

/-- One instance of the program. The same upper tariff covers every
table at the advertised price and a measurable witness at (16,1).
The number of calls counts the rate and the real and imaginary parts
of all entries of each gate occurrence. -/
def Instance (d K T j : ℕ) (Z : ℝ) (σ : ℕ → Fin 4) (L : ℕ) (γ ε price : ℝ) : Prop :=
  (∃ b : ℕ → Bool, Represents b ε) ∧
  ∀ (he : 0 < ε) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (b : ℕ → Bool) (hb : Represents b ε),
    let R := AccuracyInput.read b (first_exists hb he)
    let M := R.1
    let n := L*L
    Fintype.card (Call σ L d) ≤ 16*d*n + 1 ∧
    request d n M ≤ digitFactor d Z * n ∧
    Fintype.card (Tape L M) = 2 ^ randomBits n M ∧
    randomBits n M ≤ 2 * digitFactor 0 Z * n^2 ∧
    (∃ z : Ensemble σ L d → Batch σ L d, Regular z ∧
      ∀ X, Accept (embed X) γ M (max T 16) (max j 1) (z X)) ∧
    (∀ (X : Ensemble σ L d) (y : Batch σ L d),
      Accept (embed X) γ M (max T 16) (max j 1) y →
      ∀ s : Tape L M, (R.2 : ℝ) + ((sample K M y s).2 : ℝ) ≤ price) ∧
    ∀ z : Ensemble σ L d → Batch σ L d, Regular z →
      (∀ X, Accept (embed X) γ M (max T 16) (max j 1) (z X)) →
      Risk (productHaar (Index σ L d)) (fun X => discrepancy h₀ h₁ K M X (z X)) ε

theorem of_finite (h : FiniteRun d K Z (max T 16) (max j 1) P p)
    (hσ : Cyclic σ) (hL : 1 ≤ L) (he : 0 < ε) (hu : ε ≤ 1)
    (hr : Sufficient Z (L*L) γ ε) {price : ℝ}
    (hc : P * (size L / ε) ^ p ≤ price) : Instance d K T j Z σ L γ ε price := by
  obtain ⟨hb,hb'⟩ := h ε he hu
  refine ⟨hb,?_⟩
  intro he' h₀ h₁ b hrep R M n
  obtain ⟨calls,tapes,⟨w,hw,hW⟩,ht,hm⟩ := hb' b hrep hσ L γ hL h₀ h₁
  obtain ⟨prec,bits,mean⟩ := hm hr
  refine ⟨calls,prec,tapes,bits,
    ⟨w,hw,fun X => (hW X).widen (le_max_right _ _) (le_max_right _ _)⟩,
    fun X y hy s => (ht X y hy s).trans hc,?_⟩
  intro z hz hmodel
  obtain ⟨hi,hmean⟩ := mean z hz hmodel
  exact of_mean (measurable h₀ h₁ hz hmodel K)
    (fun _ => RouteBudget.tv_nonnegative _ _) hi hmean

/-- A strict surplus in the coefficient absorbs the constant factor 2A.
This holds simultaneously over all tolerance and noise sequences in
the specified region, even when they vary with the schedule. -/
theorem surplus (hZ : 0 < Z) (hc : Z*a < c) (hA : 0 < A) :
    ∀ᶠ L in atTop, ∀ ε γ : ℝ, 0 < ε → 1/ε ≤ A*(size L)^a →
      c*log (size L)/size L ≤ γ → Sufficient Z (L*L) γ ε := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_atTop.mp (log_size_atTop.const_mul_atTop (sub_pos.mpr hc)) (Z*log (2*A))]
    with L hL hh
  intro ε γ he hi hr
  have hn := zero_lt_one.trans_le (size_ge_one hL)
  have ht : 2/ε ≤ (2*A)*(size L)^a := by
    calc
      _ = 2*(1/ε) := by ring
      _ ≤ 2*(A*(size L)^a) := mul_le_mul_of_nonneg_left hi (by norm_num)
      _ = _ := (mul_assoc _ _ _).symm
  left
  change Z * log (2/ε) ≤ size L * γ
  rw [div_le_iff₀ hn, mul_comm γ] at hr
  refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ht) hZ.le).trans ?_
  rw [log_mul (by positivity) (by positivity),log_rpow hn]
  linarith

/-- Equality c = Z*a still misses the additive log 2 for the exact
target n⁻ᵃ. This is an iff for the sufficient tests, not for samplability. -/
theorem test_iff (hZ : 0 < Z) :
    (∀ᶠ L in atTop, Sufficient Z (L*L) (c*log (size L)/size L) ((size L)^(-a))) ↔
      Z*a < c := by
  constructor
  · intro h
    obtain ⟨L,hL,hr⟩ := ((eventually_ge_atTop 2).and h).exists
    have hn := zero_lt_one.trans_le (size_ge_one (by omega : 1 ≤ L))
    have hn' : 1 < size L := by
      unfold size
      exact_mod_cast (show 1 < L*L by nlinarith)
    have hs := (NewLogScale.sufficient_iff hZ (by positivity : 0 < size L ^ (-a))
      (by nlinarith : 2 ≤ L*L)).mp hr
    change Z * log (2 / size L ^ (-a)) ≤ size L * (c*log (size L)/size L) at hs
    rw [log_div (by norm_num) (by positivity),log_rpow hn,mul_div_cancel₀ _ hn.ne'] at hs
    apply lt_of_mul_lt_mul_right _ (log_pos hn').le
    linarith [mul_pos hZ (log_pos (by norm_num : (1:ℝ) < 2))]
  · intro hc
    filter_upwards [eventually_ge_atTop 1, surplus hZ hc one_pos] with L hL h
    have hn := zero_lt_one.trans_le (size_ge_one hL)
    exact h _ _ (by positivity) (by rw [rpow_neg hn.le, one_div, inv_inv, one_mul]) le_rfl

end Paper.ReleaseRates
