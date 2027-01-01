import Paper.Seeded.BandAccuracy
import Paper.Seeded.BandGeometry
import Paper.Seeded.Readout

/-!
# Theorem 2, encoded sampler and rounded readout

ArXiv SM "sm:bands", last paragraph, and "sm:thm:channel". The premise
below is the estimate for **rounded transitions** obtained by the second
chain comparison. A bound on the exact sampler alone would not suffice.

The budget at tolerance ε is ε/2 for the sharp window estimate, ε/4 for
local numerical errors, and ε/4 for the mask and fill draws. A single
coefficient K works both in K log(2n/ε) and in K log(2/ε). Small lattices
use full history, without assuming any two-point estimate there.

As in Paper.Seeded.Readout, the finite input includes encoded rotated gates and
rounded mask and fill parameters. No runtime or oracle guarantee is made.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandReadout

open Finset Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.HaarMeasure Paper.Seeded.Sampler Paper.Seeded.ChannelsConcrete Paper.Seeded.GatePrecision
open Paper.Seeded.FinitePrecision Paper.Seeded.IntegerQuery Paper.Seeded.AdaptiveWindow Paper.Seeded.Readout
open Paper.Seeded.BandAccuracy Paper.Seeded.BandGeometry

noncomputable section

/-- The large-grid input. The tolerance δ controls only the bit budget. -/
def RoundedBound (d : ℕ) (c C : ℝ) : Prop :=
  ∀ (L w : ℕ) (δ γ : ℝ), 2 ≤ L → 12 * D d ≤ L → w ≤ L / 4 →
    0 < δ → δ ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    (∫ U, roundedTV L d w (coinBits (L*L) δ) γ U
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
      C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ))) + δ/2

/-- Retained-site guarantee with enough slack for two rounded readout
probabilities. This includes both branches of the adaptive width. -/
def Ready (d : ℕ) (K : ℝ) : Prop :=
  ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    K * log (2/ε) ≤ ↑(L*L) * γ →
    let w := window L (K * log (2 * ↑(L*L) / ε))
    let b := coinBits (L*L) (ε/2)
    (∫ U, roundedTV L d w b γ U ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
      ε/2 + ε/4

variable {L d : ℕ} {c C K : ℝ}

/-- Full history removes the truncation term even when the coarse grid
has no blocks. Numerical transition errors still require a budget. -/
theorem full_history_rounded (d : ℕ) (hL : 2 ≤ L) {ε γ : ℝ} (he : 0 < ε)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    (∫ U, roundedTV L d L (coinBits (L*L) (ε/2)) γ U
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε/4 := by
  have h (U : Gates L d) :
      roundedTV L d L (coinBits (L*L) (ε/2)) γ U ≤ ε/4 := by
    have ht := roundedTV_le (show 0 < L*L by nlinarith) L (half_pos he) hg hg' U
    rw [prediction_full] at ht
    linarith
  refine (integral_mono (roundedTV_integrable L d L _ γ) (integrable_const _) h).trans_eq ?_
  simp

private theorem lower_log {n ε : ℝ} (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1) :
    log 2 ≤ log (2*n/ε) :=
  log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))

/-- A large enough coefficient forces the short-window branch to lie in
the size range covered by the geometric proof. -/
theorem short_implies_large (d : ℕ) (hK : ↑(12 * D d) / log 2 ≤ K) (hK' : 0 < K)
    (hL : 2 ≤ L) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hw : ⌈K * log (2 * (↑(L*L) : ℝ) / ε)⌉₊ ≤ L / 4) :
    12 * D d ≤ L := by
  have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast (show 1 ≤ L*L by nlinarith)
  have hsmall := (div_le_iff₀ (show 0 < log (2:ℝ) from log_pos (by norm_num))).mp hK
  have ht := hsmall.trans (mul_le_mul_of_nonneg_left (lower_log hn he he') hK'.le)
  have hceil : (⌈K * log (2 * (↑(L*L) : ℝ) / ε)⌉₊ : ℝ) ≤ L :=
    Nat.cast_le.mpr (hw.trans (Nat.div_le_self _ _))
  exact_mod_cast ht.trans ((Nat.le_ceil _).trans hceil)

/-- Choose K once for all sizes, tolerances and replacement rates. -/
theorem to_ready (_hd : 2 ≤ d) (hc : 0 < c) (hC : 0 < C) (hB : RoundedBound d c C) :
    ∃ K : ℝ, 0 < K ∧ Ready d K := by
  let K := max (scale c C) (↑(12 * D d) / log 2)
  have hK : scale c C ≤ K := le_max_left _ _
  have hp := (scale_pos hc C).trans_le hK
  refine ⟨K,hp,?_⟩
  intro L ε γ hL he he' hg hg' hμ w b
  unfold w window
  split
  · rename_i hw
    have hsize := short_implies_large d (le_max_right _ _) hp hL he he' hw
    have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast (show 1 ≤ L*L by nlinarith)
    have h₂ : 0 < log (2:ℝ) := log_pos (by norm_num)
    have hlog := h₂.le.trans (lower_log hn he he')
    have hlog' : 0 ≤ log (2/ε) := by
      simpa only [mul_one] using h₂.le.trans (lower_log le_rfl he he')
    have hb := refined_budget hc hC hn he he'
      ((mul_le_mul_of_nonneg_right hK hlog).trans (Nat.le_ceil _))
      ((mul_le_mul_of_nonneg_right hK hlog').trans hμ)
    exact (hB L _ (ε/2) γ hL hsize hw (half_pos he) (by linarith) hg hg').trans
      (add_le_add hb (by linarith))
  · exact (full_history_rounded d hL he hg hg').trans
      (le_add_of_nonneg_left (half_pos he).le)


/-! ## From retained outcomes to the actual rounded channel law

The change of variables is the same as in Paper.Seeded.FinitePrecision.dyadic_channel.
Here we isolate it at arbitrary fixed w,b, independently of any noise threshold.
No regularity of rounding under tiny changes in the gate is assumed. -/

theorem dyadic_reduction (hd : 2 ≤ d) (N : QubitChannel) (hL : 2 ≤ L) (w b : ℕ) :
    let μ := circuitHaar (Fin (circuitEdges L d).length)
    let f := fun U : Gates L d =>
      tv (noisyBorn N (circuitState L d U)) (dyadicChannel N w b U)
    Integrable f μ ∧
      (∫ U, f U ∂μ) ≤ ∫ U, roundedTV L d w b (gammaEff N) U ∂μ := by
  intro μ f
  obtain ⟨hl,hlh,hh⟩ := lam_bounds N
  obtain ⟨hg,hg',hq,hq',_⟩ := rate_bounds hl hlh hh
  let V := absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
    (fun _ => eigenUnitary N)
  let shift : Gates L d ≃ᵐ Gates L d :=
    (Homeomorph.piCongrRight fun k => Homeomorph.mulLeft (V k)).toMeasurableEquiv
  have hmp : MeasurePreserving shift μ μ :=
    measurePreserving_pi (fun _ => haarU4) (fun _ => haarU4)
      (fun k => measurePreserving_mul_left haarU4 (V k))
  have he : f = filledTV L d w b (gammaEff N) (fillBias N) ∘ shift := by
    funext U
    let p := bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U))
    have ha : circuitBorn L d (shift U) = p := by
      unfold circuitBorn p
      rw [circuitState_absorb_singles hL hd (fun _ => eigenUnitary N) U]
      rfl
    have ht : noisyBorn N (circuitState L d U) = fill (gammaEff N) (fillBias N) (marginalDist p) := by
      funext x
      rw [noisyBorn_eq_mask_mixture, powerset_univ]
      apply sum_congr rfl
      intro S _
      dsimp only
      rw [push_marginalDist_fillKernel, mul_assoc]
    have hr : FinitePrecision.rotated N U = shift U := by
      rw [FinitePrecision.rotated, dif_pos ⟨hL, hd⟩]
      rfl
    have hlaw : seedLaw (shift U) w (L * L + b) b =
        (fun T => (rule (shift U) (L * L + b) b).law T w) :=
      funext (seedLaw_eq _ _ _ _)
    simp only [f, Function.comp_apply, filledTV, ht, ha, dyadicChannel, hr, hlaw]
  rw [he]
  have hI := filledTV_integrable L d w b hg hg' hq hq'
  refine ⟨(hmp.integrable_comp_emb shift.measurableEmbedding).mpr hI, ?_⟩
  exact (hmp.integral_comp' _).le.trans (integral_mono hI
    (roundedTV_integrable L d w b _) (filledTV_le w b hg hg' hq hq'))

/-- Rounding the two readout parameters costs at most ε/4 when the b-bit
random words are chosen for local tolerance ε/2. -/
theorem readout_budget (hL : 2 ≤ L) {ε : ℝ} (he : 0 < ε) :
    let b := coinBits (L*L) (ε/2)
    (↑(L*L) : ℝ) * (1 / 2 ^ b + 1 / 2 ^ b) ≤ ε / 4 := by
  intro b
  have hh := dyadic_budget (show 0 < L*L by nlinarith) (half_pos he)
  change (↑(L*L) : ℝ) * ((2 : ℝ) ^ (L*L) * (1 / 2 ^ (L*L+b)) + 1 / 2 ^ b) ≤ ε / 2 / 2 at hh
  rw [pow_add, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)] at hh
  exact hh.trans_eq (by ring)

/-- Rounded mask, fill, and retained draws for a known homogeneous channel.
The premise Ready includes a quantified guarantee on the retained draws. -/
theorem encoded_channel (hd : 2 ≤ d) (hA : Ready d K)
    (N : QubitChannel) (hL : 2 ≤ L) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hr : K * log (2/ε) ≤ ↑(L*L) * gammaEff N) :
    let w := window L (K * log (2 * ↑(L*L) / ε))
    let b := coinBits (L*L) (ε/2)
    let μ := circuitHaar (Fin (circuitEdges L d).length)
    Integrable (error L d N w b) μ ∧ (∫ U, error L d N w b U ∂μ) ≤ ε := by
  intro w b μ
  let f := fun U : Gates L d =>
    tv (noisyBorn N (circuitState L d U)) (dyadicChannel N w b U)
  obtain ⟨hl,hlh,hh⟩ := lam_bounds N
  have rg := rate_bounds hl hlh hh
  obtain ⟨hi,hi'⟩ := dyadic_reduction hd N hL w b
  have hb : (∫ U, f U ∂μ) ≤ ε/2 + ε/4 :=
    hi'.trans (hA L ε (gammaEff N) hL he he' rg.1 rg.2.1 hr)
  have ht (U : Gates L d) : error L d N w b U ≤ f U + ε/4 :=
    (tv_triangle _ (dyadicChannel N w b U) _).trans
      (add_le_add le_rfl ((readout_rounding N w b U).trans (readout_budget hL he)))
  have hI : Integrable (fun U => f U + ε/4) μ := hi.add (integrable_const _)
  have hJ : Integrable (error L d N w b) μ := by
    apply hI.mono' (measurable_error N w b).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun U => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ error L d N w b U from
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))]
    exact ht U
  refine ⟨hJ, (integral_mono hJ hI ht).trans ?_⟩
  have hf : Integrable f μ := hi
  rw [integral_add hf (integrable_const (ε/4))]
  have hc : (∫ _ : Gates L d, ε/4 ∂μ) = ε/4 := by unfold μ; simp
  rw [hc]
  linarith

/-- Theorem 2 with the encoded depolarizing law. Expected replacements
need only exceed K log(2/ε), independent of n at fixed precision. -/
theorem encoded_depolarizing (hd : 2 ≤ d) (hA : Ready d K)
    (hL : 2 ≤ L) {ε γ : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hr : K * log (2/ε) ≤ ↑(L*L) * γ) :
    let N := depolarizingChannel γ hg hg'
    let w := window L (K * log (2 * ↑(L*L) / ε))
    let b := coinBits (L*L) (ε/2)
    let μ := circuitHaar (Fin (circuitEdges L d).length)
    Integrable (error L d N w b) μ ∧ (∫ U, error L d N w b U ∂μ) ≤ ε :=
  encoded_channel hd hA (depolarizingChannel γ hg hg') hL he he'
    (by rw [(table1_depolarizing hg hg').1]; exact hr)

/-- Exact first moment of the Bernoulli mask, by separating one site at a time. -/
theorem mask_first_moment (L : ℕ) (γ : ℝ) :
    (∑ S : Finset (Site L), maskWeight γ S * (S.card : ℝ)) = ↑(L*L) * γ := by
  have hp (i : Site L) :
      (∑ S : Finset (Site L), maskWeight γ S * (if i ∈ S then (1:ℝ) else 0)) = γ := by
    rw [Paper.Seeded.MainTheorems.maskWeight_split {i} γ (fun S => if i ∈ S then (1:ℝ) else 0)]
    let R : Finset (Site L) := univ \ {i}
    have hs : ({i} : Finset (Site L)).powerset = {∅, {i}} := by
      ext S
      simp only [mem_powerset, subset_singleton_iff, mem_insert, mem_singleton]
    have hr : (∑ S ∈ R.powerset, Paper.Seeded.SingleSiteConcrete.maskWeightOn R γ S * γ) = γ := by
      rw [← sum_mul, Paper.Seeded.MainTheorems.maskWeightOn_sum_one, one_mul]
    refine Eq.trans ?_ hr
    apply sum_congr rfl
    intro S hS
    have hi : i ∉ S := fun hi => (mem_sdiff.mp (mem_powerset.mp hS hi)).2 (mem_singleton_self _)
    simp [hs, hi, Paper.Seeded.SingleSiteConcrete.maskWeightOn, R]
  have hcard (S : Finset (Site L)) :
      (S.card : ℝ) = ∑ i : Site L, if i ∈ S then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hcard, mul_sum]
  rw [sum_comm]
  simp_rw [hp]
  simp [Site]

/-- At fixed tolerance, the short branch works eventually at the threshold
itself. The ideal expected replacement count is independent of L. The
actual dyadic mask has at most this many replacements in expectation. -/
theorem constant_expected_count (hd : 2 ≤ d) (hK : 0 < K) (hA : Ready d K)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let n : ℝ := ↑(L*L)
      let γ := K * log (2/ε) / n
      let w := ⌈K * log (2*n/ε)⌉₊
      let b := coinBits (L*L) (ε/2)
      let μ := circuitHaar (Fin (circuitEdges L d).length)
      2 ≤ L ∧ 0 < γ ∧ n * γ = K * log (2/ε) ∧ 1 ≤ w ∧ w ≤ L/4 ∧
      (∑ S : Finset (Site L), maskWeight γ S * (S.card : ℝ)) = K * log (2/ε) ∧
      (∑ S : Finset (Site L), maskWeight (down b γ) S * (S.card : ℝ)) ≤ K * log (2/ε) ∧
      ∃ h0 : 0 ≤ γ, ∃ h1 : γ ≤ 1,
        let N := depolarizingChannel γ h0 h1
        Integrable (error L d N w b) μ ∧ (∫ U, error L d N w b U ∂μ) ≤ ε := by
  obtain ⟨L₀,h⟩ := Paper.Seeded.Consequences.feasible_windows hK
    (show (0:ℝ) < 1 by norm_num) (half_pos he) (by linarith)
  refine ⟨L₀, ?_⟩
  intro L hL n γ w b μ
  have hs := h L hL
  dsimp only at hs
  rw [show (↑(L*L):ℝ)/(ε/2) = 2*n/ε by unfold n; ring, mul_one] at hs
  obtain ⟨h2, hw, hshort, hbound⟩ := hs
  have hn : 1 ≤ n := by unfold n; exact_mod_cast show 1 ≤ L*L by nlinarith
  have hn0 : 0 < n := by linarith
  have hg : 0 < γ :=
    div_pos (mul_pos hK (log_pos ((lt_div_iff₀ he).mpr (by linarith)))) hn0
  have heq : n * γ = K * log (2/ε) := mul_div_cancel₀ _ hn0.ne'
  have hgl : γ ≤ 1 := by
    apply (div_le_iff₀ hn0).mpr
    rw [one_mul]
    refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) hK.le).trans hbound
    exact div_le_div_of_nonneg_right (by linarith) he.le
  refine ⟨h2, hg, heq, hw, hshort, (mask_first_moment L _).trans heq, ?_, hg.le, hgl, ?_⟩
  · rw [mask_first_moment]
    exact (mul_le_mul_of_nonneg_left (down_bounds b hg.le).2.1 hn0.le).trans_eq heq
  · have hh := encoded_depolarizing hd hA h2 he he' hg.le hgl heq.ge
    dsimp only at hh
    rw [window, if_pos hshort] at hh
    exact hh

end
end Paper.Seeded.BandReadout
