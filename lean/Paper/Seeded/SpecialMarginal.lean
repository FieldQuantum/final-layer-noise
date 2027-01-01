import Paper.Seeded.PhaseReady
import Paper.Seeded.SpecialHaar

/-!
# Sampling ideal marginals with a supplied uniform mask

ArXiv 'sm:cor:fixed' and 'cor:fixed', distributional guarantees. The
mask is uniform among the k-element subsets, independently of the SU(4)
gates. For each pair of inputs, 'Paper.Seeded.Consequences.maskTV' uses the
actual law induced by uniform finite words on the retained sites.
The algorithm receives the mask. Bernoulli losses are used only to bound
the expectation, so there is no cost for rounding a mask probability.

These statements concern the encoded sampler and its error, without a
claim about running time or obtaining the input encoding.
-/

set_option autoImplicit false
namespace Paper.Seeded.SpecialMarginal

open Finset Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.MainTheorems Paper.HaarMeasure Paper.Seeded.SpecialHaar
open Paper.Seeded.FinitePrecision Paper.Seeded.GatePrecision Paper.Seeded.IntegerQuery Paper.Seeded.AdaptiveWindow
open Paper.Seeded.FixedCount Paper.Seeded.Consequences

noncomputable section

variable {L d k : ℕ} {K ε γ : ℝ}

/-- Both the ideal marginal and the finite-word law are measurable in U. -/
theorem measurable_maskTV (L d w b : ℕ) (S : Finset (Site L)) :
    Measurable (maskTV L d w b S) := by
  unfold maskTV
  simp_rw [seedLaw_eq]
  refine (Finset.measurable_sum _ fun z _ => ?_).div measurable_const
  have hm : Measurable fun U => marginalDist (circuitBorn L d U) (univ \ S) z :=
    Finset.measurable_sum _ fun x _ => (continuous_circuitBorn L d x).measurable
  exact continuous_abs.measurable.comp (hm.sub (measurable_rule _ _ _ _ z))

theorem integrable_maskTV (L d w b : ℕ) (S : Finset (Site L)) :
    Integrable (maskTV L d w b S) (circuitSU (Fin (circuitEdges L d).length)) := by
  refine Integrable.mono' (integrable_const 1)
    (measurable_maskTV L d w b S).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ maskTV L d w b S U from
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))]
  rw [maskTV, seedLaw_eq]
  exact tv_le_one_of_prob (sampler_marginalDist_nonneg (circuitBorn_nonneg L d U) _)
    (sampler_marginalDist_sum_one (circuitBorn_sum L d U) _)
    (WindowRule.law_nonneg _ _ _) (WindowRule.law_sum_one _ _ _)

/-- Independent losses at rate γ. The gate projection is kept inside
the encoded rule when applying the uniform phase estimate. -/
theorem encoded_mean (h : PhaseReady.Ready d K) (hL : 2 ≤ L)
    (he : 0 < ε) (he' : ε ≤ 1) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hr : K * log (2/ε) ≤ ↑(L*L) * γ) :
    let w := window L (K * log (2 * ↑(L*L) / ε))
    let b := coinBits (L*L) (ε/2)
    let ν := circuitSU (Fin (circuitEdges L d).length)
    (∑ S, maskWeight γ S * ∫ U, maskTV L d w b S U ∂ν) ≤ ε := by
  intro w b ν
  let F := fun U => ∑ S, maskWeight γ S * maskTV L d w b S U
  have hm : Measurable F := Finset.measurable_sum _ fun S _ =>
    measurable_const.mul (measurable_maskTV L d w b S)
  have hf : F = roundedTV L d w b γ := by
    funext U
    simp only [F, maskTV, seedLaw_eq, roundedTV]
  have ht : (∫ U, F U ∂ν) ≤ ε := by
    rw [transfer F hm, hf]
    exact (h L ε γ hL he he' hg hg' hr _ (circuit_preserving _).measurable
      (fun U j => project_phase (U j))).trans (by linarith)
  unfold F at ht
  rw [integral_finset_sum _ fun S _ => (integrable_maskTV L d w b S).const_mul _] at ht
  simpa only [integral_const_mul] using ht

/-- Condition on the cardinality and apply Markov's inequality to the
joint experiment. The same argument includes k = n. -/
theorem conditioned (h : PhaseReady.Ready d K) (hK : 0 < K)
    (hL : 2 ≤ L) (hk : k ≤ L*L) (he : 0 < ε) (he' : ε ≤ 1) :
    let n := L*L
    let δ := ε / (↑n + 1)
    let w := window L (K * log (2 * ↑n / δ))
    let f := maskTV L d w (coinBits n (δ/2))
    let ν := circuitSU (Fin (circuitEdges L d).length)
    K * log (↑n * (↑n + 1) / ε) ≤ k →
    uniformMean k (fun S => ∫ U, f S U ∂ν) ≤ ε ∧
      ∀ t : ℝ, 0 < t → uniformMean k (fun S => ν.real {U | t ≤ f S U}) ≤ ε / t := by
  intro n δ w f ν hz
  have hn : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ L*L by nlinarith)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let p := (k : ℝ) / n
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hn0).mpr (by unfold n; exact_mod_cast hk)
  have hm : ↑n * p = (k : ℝ) := mul_div_cancel₀ _ hn0.ne'
  have hr : K * log (2/δ) ≤ ↑n * p := by
    rw [hm]
    refine le_trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) hK.le) hz
    rw [show 2 / δ = 2 * (↑n + 1) / ε by unfold δ; field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) he.le
  have hnn (S : Finset (Site L)) (U : Gates L d) : 0 ≤ f S U :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have havg : uniformMean k (fun S => ∫ U, f S U ∂ν) ≤ ε := by
    refine (condition_on_count (n := n) (by simp [n, Site]) hp hp' hk hm
      (fun S => integral_nonneg (hnn S))).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (encoded_mean h hL hδ hδ' hp hp' hr) (by positivity)).trans_eq
      (mul_div_cancel₀ ε (by positivity : (↑n : ℝ) + 1 ≠ 0))
  refine ⟨havg, fun t ht => (le_div_iff₀ ht).mpr ?_⟩
  apply le_trans _ havg
  unfold uniformMean
  rw [div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro S _
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (hnn S))
    (integrable_maskTV L d _ _ S) t

/-- Supplement 'sm:cor:fixed', with the Markov bound for every threshold. -/
theorem fixed_count :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L k : ℕ) (ε : ℝ), 2 ≤ L → k ≤ L*L → 0 < ε → ε ≤ 1 →
        let n := L*L
        let δ := ε / (↑n + 1)
        let w := window L (K * log (2 * ↑n / δ))
        let f := maskTV L d w (coinBits n (δ/2))
        let ν := circuitSU (Fin (circuitEdges L d).length)
        K * log (↑n * (↑n + 1) / ε) ≤ k →
        uniformMean k (fun S => ∫ U, f S U ∂ν) ≤ ε ∧
          ∀ t : ℝ, 0 < t → uniformMean k (fun S => ν.real {U | t ≤ f S U}) ≤ ε / t := by
  obtain ⟨d₀,h₀,h⟩ := PhaseReady.ready
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨K,hK,ha⟩ := h d hd
  exact ⟨K,hK,fun _ _ _ hL hk he he' => conditioned ha hK hL hk he he'⟩

/-- Success and failure are complementary events, also after the uniform
average. The denominator is nonzero by k ≤ n. -/
private theorem success_add_failure (hk : k ≤ L*L) (w b : ℕ) (t : ℝ) (d : ℕ) :
    let f := maskTV L d w b
    let ν := circuitSU (Fin (circuitEdges L d).length)
    uniformMean k (fun S => ν.real {U | f S U ≤ t}) +
      uniformMean k (fun S => ν.real {U | t < f S U}) = 1 := by
  intro f ν
  have hc (S : Finset (Site L)) :
      ν.real {U | f S U ≤ t} + ν.real {U | t < f S U} = 1 := by
    have hset : {U | f S U ≤ t} = {U | t < f S U}ᶜ := by
      ext U
      change f S U ≤ t ↔ ¬ t < f S U
      exact not_lt.symm
    rw [hset, measureReal_compl (measurableSet_lt measurable_const
      (measurable_maskTV L d w b S)), sub_add_cancel, measureReal_univ_eq_one]
  have hn : 0 < ((Fintype.card (Site L)).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by simpa [Site] using hk))
  unfold uniformMean
  rw [← add_div, ← sum_add_distrib]
  simp_rw [hc]
  rw [sum_const, nsmul_eq_mul, mul_one, card_powersetCard, card_univ, div_self hn.ne']

/-- The same logarithmic coefficient bounds the loss requirement and
the unrounded width parameter. For n = L² ≥ 4 we have 2(n+1) ≤ n². -/
private theorem logarithmic_budget {n a b : ℝ} (hn : 4 ≤ n)
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) :
    let ε := n ^ (-(a+b))
    let δ := ε / (n+1)
    let z := K * log (2*n/δ)
    K * log (n*(n+1)/ε) ≤ z ∧ 0 ≤ z ∧ z ≤ K * (a+b+3) * log n := by
  intro ε δ z
  have hp : 0 < n := by linarith
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hz : z = K * log (n * (2*(n+1)) / ε) := by
    unfold z
    rw [show 2*n/δ = n * (2*(n+1)) / ε by unfold δ; field_simp; ring]
  rw [hz]
  refine ⟨mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) hK.le,
    mul_nonneg hK.le (log_nonneg ?_), ?_⟩
  · exact div_le_div_of_nonneg_right (by nlinarith) he.le
  · exact (le_div_iff₀ he).mpr (by nlinarith)
  · have hl : log (2*(n+1)) ≤ 2 * log n := by
      have hs : 2*(n+1) ≤ n^2 := by nlinarith
      simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) hs
    rw [log_div (by positivity) he.ne', log_mul hp.ne' (by positivity),
      mul_assoc K (a+b+3)]
    unfold ε
    rw [log_rpow hp]
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le

/-- Main-text 'cor:fixed', with C(d,a,b) = K(d)(a+b+3). The probability
is over independent Haar gates and a uniform k-element mask. Both events
refer to the same encoded sampler, with that mask supplied as input. -/
theorem marginals :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (a b : ℝ), 0 < a → 0 < b → ∀ (L k : ℕ), 2 ≤ L → k ≤ L*L →
        let n := L*L
        let C := K * (a+b+3)
        let ε := (n : ℝ) ^ (-(a+b))
        let δ := ε / (↑n + 1)
        let w := window L (K * log (2 * ↑n / δ))
        let f := maskTV L d w (coinBits n (δ/2))
        let ν := circuitSU (Fin (circuitEdges L d).length)
        C * log n ≤ k →
        (w : ℝ) ≤ 4 * (C * log n + 1) ∧
        uniformMean k (fun S => ν.real {U | (n : ℝ) ^ (-a) < f S U}) ≤ (n : ℝ) ^ (-b) ∧
        1 - (n : ℝ) ^ (-b) ≤ uniformMean k (fun S => ν.real {U | f S U ≤ (n : ℝ) ^ (-a)}) := by
  obtain ⟨d₀,h₀,h⟩ := fixed_count
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨K,hK,hr⟩ := h d hd
  refine ⟨K,hK,?_⟩
  intro a b ha hb L k hL hk n C ε δ w f ν hsize
  have hn : 4 ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ L*L by nlinarith)
  have hp : 0 < (n : ℝ) := by linarith
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  obtain ⟨hz,hz0,hz'⟩ := logarithmic_budget hn ha hb hK
  have hy := hz.trans (hz'.trans hsize)
  have ht : 0 < (n : ℝ) ^ (-a) := by positivity
  have ratio : ε / (n : ℝ) ^ (-a) = (n : ℝ) ^ (-b) := by
    unfold ε
    rw [← rpow_sub hp, show -(a+b) - -a = -b by ring]
  have hfail : uniformMean k (fun S => ν.real {U | (n : ℝ) ^ (-a) < f S U}) ≤
      (n : ℝ) ^ (-b) := by
    refine le_trans ?_ (((hr L k ε hL hk he he' hy).2 _ ht).trans_eq ratio)
    unfold uniformMean
    refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
    intro S _
    exact measureReal_mono (fun U hlt => (show (n : ℝ) ^ (-a) < f S U from hlt).le)
  refine ⟨(window_le L hz0).trans (by unfold C; linarith), hfail, ?_⟩
  have hc := success_add_failure hk w (coinBits n (δ/2)) ((n : ℝ) ^ (-a)) d
  exact (sub_le_iff_le_add.mpr (hc.symm.le.trans (add_le_add le_rfl hfail)))

end
end Paper.Seeded.SpecialMarginal
