import Paper.SeedSampler

/-! End-to-end error for dyadic gate coefficients and dyadic binary draws.
The Haar integral is over the TV distance for each given circuit. -/
set_option autoImplicit false
namespace Paper.FinitePrecision
open Finset Real MeasureTheory FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.Sampler Paper.MainTheorems Paper.AdaptiveWindow
open Paper.ChannelsConcrete Paper.GatePrecision Paper.IntegerQuery
noncomputable section

def prediction (L d w : ℕ) (γ : ℝ) (U : Gates L d) : ℝ :=
  (∑ i : Site L, ∑ S : Finset (Site L),
    maskWeight γ S * deltaSite (circuitBorn L d U) (univ \ S) w i) / 2

def roundedTV (L d w b : ℕ) (γ : ℝ) (U : Gates L d) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S *
    tv (marginalDist (circuitBorn L d U) (univ \ S))
      ((rule U (L * L + b) b).law (univ \ S) w)

theorem prediction_integrable (L d w : ℕ) (γ : ℝ) :
    Integrable (prediction L d w γ) (circuitHaar (Fin (circuitEdges L d).length)) :=
  (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun S _ =>
    (integrable_deltaSite (univ \ S) w i).const_mul (maskWeight γ S)).div_const _

theorem integrable_gate_tv {L d : ℕ} (T : Finset (Site L)) (w m b : ℕ) :
    Integrable (fun U : Gates L d => tv (marginalDist (circuitBorn L d U) T)
      ((rule U m b).law T w)) (circuitHaar (Fin (circuitEdges L d).length)) :=
  integrable_rule_tv T w (fun U => rule U m b) (measurable_rule T w m b)

theorem roundedTV_integrable (L d w b : ℕ) (γ : ℝ) :
    Integrable (roundedTV L d w b γ) (circuitHaar (Fin (circuitEdges L d).length)) :=
  integrable_finset_sum _ fun S _ =>
    (integrable_gate_tv (univ \ S) w (L * L + b) b).const_mul (maskWeight γ S)

theorem roundedTV_le {L d : ℕ} (hn : 0 < L * L) (w : ℕ) {ε γ : ℝ} (hε : 0 < ε)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (U : Gates L d) :
    roundedTV L d w (coinBits (L * L) ε) γ U ≤ prediction L d w γ U + ε / 2 := by
  let b := coinBits (L * L) ε
  calc
    _ ≤ ∑ S : Finset (Site L), maskWeight γ S *
        ((∑ i, deltaSite (circuitBorn L d U) (univ \ S) w i) / 2 + ε / 2) := by
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))
      exact (tv_of_local (circuitBorn_nonneg L d U) (circuitBorn_sum L d U)
        (rule_accuracy U (L * L + b) b) (univ \ S) w).trans (add_le_add le_rfl (dyadic_budget hn hε))
    _ = _ := by
      have hm : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
        rw [← powerset_univ]
        exact mask_normalized γ
      simp_rw [mul_add, ← mul_div_assoc, mul_sum]
      rw [sum_add_distrib, ← sum_div, ← sum_div, ← sum_mul, hm, one_mul, sum_comm]
      rfl

theorem prediction_full (L d : ℕ) (γ : ℝ) (U : Gates L d) :
    prediction L d L γ U = 0 := by
  have hwin (s : Site L) : windowOf L s = pastOf s := by
    apply filter_true_of_mem
    intro j _
    have := s.1.2
    omega
  simp [prediction, deltaSite, retainedWindow, hwin]

/-- Apply the prediction estimate before bounding the total variation of the sampler.
The predicted error vanishes on the full-history branch, including tiny grids. -/
theorem adaptive_prediction :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L * L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
        let n : ℝ := ↑(L * L)
        let z := K * log (n / ε)
        z ≤ n * γ →
        (∫ U, prediction L d (window L z) γ U ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε / 2 := by
  obtain ⟨d₀, h16, h⟩ := concrete_prediction_bound
  refine ⟨d₀, h16, fun d hd => ?_⟩
  obtain ⟨C, c, hC, hc, hb⟩ := h d hd
  obtain ⟨K, hK, hk⟩ := logarithmic_window (show 0 < C / 36 by positivity) hc
  refine ⟨K, hK, ?_⟩
  intro L ε γ hn hε hε' hγ hγ' n z hz
  unfold window
  split
  · rename_i hw
    have hL : 1 ≤ L := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hmain := hb L _ γ hL hw hγ hγ'
    have hbudget := hk n ε _ γ (by unfold n; exact_mod_cast hn) hε hε' (Nat.le_ceil z) hz
    unfold prediction
    rw [integral_div, integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun S _ =>
      (integrable_deltaSite (univ \ S) ⌈z⌉₊ i).const_mul _)]
    dsimp only at hmain
    unfold n at hbudget
    linarith
  · simp [prediction_full]; positivity

/-- The concrete average is over both a Haar-random circuit and an independent mask. -/
def RoundedGuarantee (d : ℕ) (K : ℝ) : Prop :=
  ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L * L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    let z := K * log (↑(L * L) / ε)
    z ≤ ↑(L * L) * γ →
    (∫ U, roundedTV L d (window L z) (coinBits (L * L) ε) γ U
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε

theorem concrete_dyadic_retained :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧ RoundedGuarantee d K := by
  obtain ⟨d₀, h16, h⟩ := adaptive_prediction
  refine ⟨d₀, h16, fun d hd => ?_⟩
  obtain ⟨K, hK, hpred⟩ := h d hd
  refine ⟨K, hK, ?_⟩
  intro L ε γ hn hε hε' hγ hγ' z hz
  let w := window L z
  have hI := prediction_integrable L d w γ
  apply (integral_mono (roundedTV_integrable L d w (coinBits (L * L) ε) γ)
    (hI.add (integrable_const (ε / 2))) (roundedTV_le (by omega) w hε hγ hγ')).trans
  simp only [Pi.add_apply]
  rw [integral_add hI (integrable_const (ε / 2))]
  have he : (∫ _ : Gates L d, ε / 2 ∂circuitHaar (Fin (circuitEdges L d).length)) = ε / 2 := by simp
  rw [he]
  exact (add_le_add (hpred L ε γ hn hε hε' hγ hγ' hz) le_rfl).trans (by linarith)

variable {L d : ℕ}

/-- Exact mask draws and exact common fill probability. Only the retained transitions
are rounded. -/
def fill (γ q : ℝ) (law : ∀ T : Finset (Site L), (↥T → Bool) → ℝ) : (Site L → Bool) → ℝ :=
  push (fun S : Finset (Site L) => maskWeight γ S)
    (fun S => push (law (univ \ S)) (fillKernel q S))

def filledTV (L d w b : ℕ) (γ q : ℝ) (U : Gates L d) : ℝ :=
  let p := circuitBorn L d U
  tv (fill γ q (marginalDist p)) (fill γ q (fun T => (rule U (L * L + b) b).law T w))

theorem filledTV_le (w b : ℕ) {γ q : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (U : Gates L d) :
    filledTV L d w b γ q U ≤ roundedTV L d w b γ U :=
  tv_readout (w := fun S : Finset (Site L) => maskWeight γ S)
    (fun _ => mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))
    (fun S => marginalDist (circuitBorn L d U) (univ \ S))
    (fun S => (rule U (L * L + b) b).law (univ \ S) w)
    _ (fillKernel_stochastic hq hq')

theorem filledTV_integrable (L d w b : ℕ) {γ q : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Integrable (filledTV L d w b γ q) (circuitHaar (Fin (circuitEdges L d).length)) := by
  have hm : Measurable (filledTV L d w b γ q) := by
    unfold filledTV tv fill push
    refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
    apply continuous_abs.measurable.comp
    exact (Finset.measurable_sum _ fun S _ => measurable_const.mul
      (Finset.measurable_sum _ fun z _ =>
        (Finset.measurable_sum _ fun y _ => (continuous_circuitBorn L d y).measurable).mul
          measurable_const)).sub
      (Finset.measurable_sum _ fun S _ => measurable_const.mul
        (Finset.measurable_sum _ fun z _ =>
          (measurable_rule (univ \ S) w (L * L + b) b z).mul measurable_const))
  refine Integrable.mono' (roundedTV_integrable L d w b γ) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  have hnn : 0 ≤ filledTV L d w b γ q U :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact filledTV_le w b hγ hγ' hq hq' U

/-- Includes fair fill (q=1/2) and biased independent fill. -/
theorem dyadic_filled {K : ℝ} (h : RoundedGuarantee d K) (hn : 2 ≤ L * L)
    {ε γ q : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : K * log (↑(L * L) / ε) ≤ ↑(L * L) * γ) :
    let w := window L (K * log (↑(L * L) / ε))
    let b := coinBits (L * L) ε
    (∫ U, filledTV L d w b γ q U ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε := by
  intro w b
  exact (integral_mono (filledTV_integrable L d w b hγ hγ' hq hq')
    (roundedTV_integrable L d w b γ) (filledTV_le w b hγ hγ' hq hq')).trans
    (h L ε γ hn hε hε' hγ hγ' hr)

/-- Rotate before encoding. The theorem uses L,d ≥ 2 so all sites are touched. -/
def rotated (N : QubitChannel) (U : Gates L d) : Gates L d :=
  if h : 2 ≤ L ∧ 2 ≤ d then
    fun k => absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty h.1 h.2)
      (fun _ => eigenUnitary N) k * U k
  else U

def dyadicChannel (N : QubitChannel) (w b : ℕ) (U : Gates L d) : (Site L → Bool) → ℝ :=
  fill (gammaEff N) (fillBias N) (seedLaw (rotated N U) w (L * L + b) b)

/-- Pointwise identity before averaging. It also applies to determinant-one inputs. -/
theorem dyadic_channel_eq (hd : 2 ≤ d) (N : QubitChannel) (hL : 2 ≤ L)
    (w b : ℕ) (U : Gates L d) :
    tv (noisyBorn N (circuitState L d U)) (dyadicChannel N w b U) =
      filledTV L d w b (gammaEff N) (fillBias N) (rotated N U) := by
  let p := bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U))
  have ha : circuitBorn L d (rotated N U) = p := by
    unfold circuitBorn p
    rw [circuitState_absorb_singles hL hd (fun _ => eigenUnitary N) U,
      rotated, dif_pos ⟨hL, hd⟩]
  have ht : noisyBorn N (circuitState L d U) = fill (gammaEff N) (fillBias N) (marginalDist p) := by
    funext x
    rw [noisyBorn_eq_mask_mixture, powerset_univ]
    apply sum_congr rfl
    intro S _
    dsimp only
    rw [push_marginalDist_fillKernel, mul_assoc]
  have hlaw : seedLaw (rotated N U) w (L * L + b) b =
      (fun T => (rule (rotated N U) (L * L + b) b).law T w) :=
    funext (seedLaw_eq _ _ _ _)
  simp only [filledTV, ht, ha, dyadicChannel, hlaw]

/-- Absorb the exact measurement rotation into the final gates, without assuming
continuity of dyadic truncation. -/
theorem dyadic_channel {K : ℝ} (hd : 2 ≤ d) (h : RoundedGuarantee d K)
    (N : QubitChannel) (hL : 2 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : K * log (↑(L * L) / ε) ≤ ↑(L * L) * gammaEff N) :
    let w := window L (K * log (↑(L * L) / ε))
    let b := coinBits (L * L) ε
    let error := fun U : Gates L d =>
      tv (noisyBorn N (circuitState L d U)) (dyadicChannel N w b U)
    Integrable error (circuitHaar (Fin (circuitEdges L d).length)) ∧
      (∫ U, error U ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε := by
  intro w b error
  obtain ⟨hl, hlh, hh⟩ := lam_bounds N
  obtain ⟨hγ, hγ', hq, hq', _⟩ := rate_bounds hl hlh hh
  let V := absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
    (fun _ => eigenUnitary N)
  let shift : Gates L d ≃ᵐ Gates L d :=
    (Homeomorph.piCongrRight fun k => Homeomorph.mulLeft (V k)).toMeasurableEquiv
  let μ := circuitHaar (Fin (circuitEdges L d).length)
  have hmp : MeasurePreserving shift μ μ :=
    measurePreserving_pi (fun _ => haarU4) (fun _ => haarU4)
      (fun k => measurePreserving_mul_left haarU4 (V k))
  have he : error = filledTV L d w b (gammaEff N) (fillBias N) ∘ shift := by
    funext U
    have hr : rotated N U = shift U := by
      rw [rotated, dif_pos ⟨hL, hd⟩]
      rfl
    exact (dyadic_channel_eq hd N hL w b U).trans (congrArg _ hr)
  rw [he]
  refine ⟨(hmp.integrable_comp_emb shift.measurableEmbedding).mpr
    (filledTV_integrable L d w b hγ hγ' hq hq'), ?_⟩
  exact (hmp.integral_comp' _).le.trans
    (dyadic_filled h (by nlinarith) hε hε' hγ hγ' hq hq' hr)

end
end Paper.FinitePrecision
