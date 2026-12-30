import Paper.BandClosure
import Paper.LossCount
import Paper.RoundingBridge
import Paper.ReadoutSeeds

/-! The remaining physical obligation for the stronger S1, expressed for the
ideal circuit error only. Conditioning, finite precision, the SU(4) ensemble
and the full-history fallback are all handled below. -/
set_option autoImplicit false
namespace Paper.BandConsequences
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.Sampler Paper.MainTheorems Paper.FinitePrecision
open Paper.AdaptiveWindow Paper.Consequences Paper.FixedCount Paper.SpecialUnitary
open Paper.ChannelsConcrete
open Paper.BandClosure Paper.LossCount Paper.RoundingBridge
noncomputable section

def Physical (P : Parameters) (d : ℕ) : Prop :=
  ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → 4*w ≤ L → 0 ≤ γ → γ ≤ 1 →
    12 * (P.D : ℝ) ≤ L → sites L * exp (-P.lam/2*w) ≤ 1 →
    Nonempty (Inputs P L w γ (retainedError L d w γ))

theorem unit_bound (L d w : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    retainedError L d w γ ≤ 1 := by
  have h (S : Finset (Site L)) : maskError L d w S ≤ 1 := by
    apply (integral_mono (integrable_tv_retained (univ \ S) w)
      (integrable_const (1 : ℝ)) (fun U => tv_le_one_of_prob
        (sampler_marginalDist_nonneg (circuitBorn_nonneg L d U) _)
        (sampler_marginalDist_sum_one (circuitBorn_sum L d U) _)
        (rowSampler_nonneg (circuitBorn_nonneg L d U) _ w)
        (rowSampler_sum_one (circuitBorn_nonneg L d U) (circuitBorn_sum L d U) _ w))).trans
    simp
  unfold retainedError
  calc
    _ ≤ ∑ S : Finset (Site L), maskWeight γ S := sum_le_sum fun S _ =>
      mul_le_of_le_one_right (mul_nonneg (pow_nonneg hγ _)
        (pow_nonneg (sub_nonneg.mpr hγ') _)) (h S)
    _ = 1 := by rw [← powerset_univ]; exact mask_normalized γ

/-- The same constants work when the requested width exceeds the short-window
range. In that case the ideal truncation error vanishes. -/
theorem adaptive_tail {P : Parameters} {d : ℕ} (hphys : Physical P d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (L : ℕ) (p z : ℝ), 1 ≤ L → 0 ≤ p → p ≤ 1 →
        let n : ℝ := ↑(L*L)
        retainedError L d (window L z) p ≤ C * (n * exp (-c * ⌈z⌉₊) + exp (-c*(n*p))) := by
  obtain ⟨C,c,hC,hc,hs⟩ := strong_S1 P
  refine ⟨C,c,hC,hc,?_⟩
  intro L p z hL hp hp' n
  by_cases hw : ⌈z⌉₊ ≤ L / 4
  · have hw' : 4*⌈z⌉₊ ≤ L := by omega
    have H : Applicable P L ⌈z⌉₊ p (retainedError L d ⌈z⌉₊ p) :=
      ⟨hL, hw', hp, hp', unit_bound _ _ _ hp hp', hphys _ _ _ hL hw' hp hp'⟩
    unfold window
    rw [if_pos hw]
    simpa only [sites, sq, n] using hs _ _ _ _ H
  · unfold window
    rw [if_neg hw]
    simp only [retainedError, maskError_full, mul_zero, sum_const_zero]
    have hC' : 0 < C := zero_lt_one.trans_le hC
    positivity

/-- The error charged beyond the ideal retained TV includes gate precision,
retained words, erasure flags and fillers. This inequality is unconditional. -/
theorem channel_additive {L d : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (N : QubitChannel)
    (w : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let b := coinBits (L*L) (ε/2)
    let μ := productHaar (CircuitIndex L d)
    let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
      (ReadoutSeeds.law N w b (embed A))
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ retainedError L d w (gammaEff N) + ε/2 := by
  intro b μ f
  obtain ⟨hl,hlh,hh⟩ := lam_bounds N
  obtain ⟨hγ,hγ',_⟩ := rate_bounds hl hlh hh
  have hn : 0 < L*L := by nlinarith
  let W := absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
    (fun _ => eigenUnitary N)
  let g := fun A => retainedTV L d w (gammaEff N) (W * embed A)
  have hg : Integrable g μ ∧ (∫ A, g A ∂μ) = retainedError L d w (gammaEff N) :=
    shifted_transfer L d w _ W
  have hf : f = fun A => Readout.error L d N w b (embed A) := by
    simp only [f, ReadoutSeeds.law_eq, Readout.error]
  have he (A) : f A ≤ g A + ε/2 := by
    have hx : Paper.FinitePrecision.rotated N (embed A) = W * embed A := dif_pos ⟨hL,hd⟩
    rw [hf]
    apply (pointwise_channel hd hL N w b (embed A)).trans
    rw [hx]
    apply (add_le_add (weighted_pointwise hn w (half_pos hε) hγ hγ' (W * embed A))
      (Readout.readout_budget hn (half_pos hε))).trans
    change g A + ε/2/2 + ε/2/2 ≤ g A + ε/2
    linarith
  have hi : Integrable (fun A => g A + ε/2) μ := hg.1.add (integrable_const _)
  have hm : Measurable f := hf.symm ▸ (Readout.measurable_error N w b).comp measurable_embed
  have hj : Integrable f μ := by
    apply hi.mono' hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun A => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ f A from
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))]
    exact he A
  refine ⟨hj,(integral_mono hj hi he).trans ?_⟩
  rw [integral_add hg.1 (integrable_const _), hg.2]
  simp [μ]

/-- Conditional S5 for the full finite-seed law, with exactly the two distinct
logarithms of the revised manuscript. The only outstanding input is Physical. -/
theorem channel {P : Parameters} {d : ℕ} (hd : 2 ≤ d) (hphys : Physical P d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
        let n : ℝ := ↑(L*L)
        let w := window L (log (4*C*n/ε)/c)
        let b := coinBits (L*L) (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
          (ReadoutSeeds.law N w b (embed A))
        log (4*C/ε)/c ≤ n * gammaEff N →
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ ε := by
  obtain ⟨C,c,hC,hc,hs⟩ := adaptive_tail hphys
  refine ⟨C,c,hC,hc,?_⟩
  intro L N ε hL hε _ n w b μ f hz
  obtain ⟨hl,hlh,hh⟩ := lam_bounds N
  obtain ⟨hγ,hγ',_⟩ := rate_bounds hl hlh hh
  obtain ⟨hi,ht⟩ := channel_additive hd hL N w hε
  refine ⟨hi,ht.trans ?_⟩
  have hn : 0 < n := Nat.cast_pos.mpr (by nlinarith)
  have he := (hs L _ (log (4*C*n/ε)/c) (by omega) hγ hγ').trans
    (BandAudit.precision hn hc (zero_lt_one.trans_le hC) hε (Nat.le_ceil _) hz)
  exact (add_le_add he le_rfl).trans_eq (add_halves ε)

/-- Conditional S6 for the actual rounded integer sampler. The input hypothesis
is uniform in the lattice and the accuracy. No hypothesis concerns rounded
probabilities, a fixed loss count, or a window wider than a quarter lattice. -/
theorem fixed {P : Parameters} {d : ℕ} (hphys : Physical P d) :
    ∃ C c K : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
      ∀ (L k : ℕ) (ε : ℝ), 1 ≤ L → k ≤ L * L → 0 < ε → ε ≤ 1 →
        K * log (2 / ε) ≤ k →
        let n := L * L
        let δ := ε / factor n k
        let w := window L (log (4*C*n/δ) / c)
        let μ := productHaar (CircuitIndex L d)
        let f := fun S A => maskTV L d w (coinBits n δ) S (embed A)
        (∀ S, Integrable (f S) μ) ∧ uniformMean k (fun S => ∫ A, f S A ∂μ) ≤ ε := by
  obtain ⟨C,c,hC,hc,hs⟩ := adaptive_tail hphys
  obtain ⟨K,hK,hk'⟩ := fixed_of_band hc hC
  refine ⟨C,c,K,hC,hc,hK,?_⟩
  intro L k ε hL hk hε hε' hz n δ w μ f
  have hn : 0 < n := Nat.mul_pos hL hL
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hδ : 0 < δ := div_pos hε (zero_lt_one.trans_le (one_le_factor n k))
  let p := (k : ℝ) / n
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hn').mpr (by unfold n; exact_mod_cast hk)
  have hm : ↑n * p = (k : ℝ) := mul_div_cancel₀ _ hn'.ne'
  have hi (S) : Integrable (f S) μ := by
    simpa only [one_mul] using mask_integrable L d w (coinBits n δ) S 1
  refine ⟨hi, ?_⟩
  let z := log (4*C*n/δ) / c
  let r : ℝ := ⌈z⌉₊
  have ht := hs L p z hL hp hp'
  have hb := weighted_su d hn w hδ hp hp'
  exact hk' (V := Site L) n k ε r p (by simp [Site, n]) hn hk hp hp' hm hε hε' hz (Nat.le_ceil z)
    (fun S => ∫ A, f S A ∂μ)
    (fun _ => integral_nonneg fun _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
    (hb.trans (add_le_add ((ideal_transfer L d w p).2.le.trans ht) le_rfl))

end
end Paper.BandConsequences
