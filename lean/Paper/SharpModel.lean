import Paper.BandParameters
import Paper.SquareFarDepol

/-!
# Exact output laws and finite retained seeds on the separately scaled tail

A single pair (C,c) is used for ideal arithmetic, for the adaptive
window and for the rounded statements at fixed depth.
-/
set_option autoImplicit false
namespace Paper.SharpModel
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.Sampler Paper.MainTheorems Paper.FinitePrecision
open Paper.AdaptiveWindow Paper.Consequences Paper.FixedCount Paper.SpecialUnitary
open Paper.ChannelsConcrete Paper.BandClosure Paper.BandConsequences Paper.RoundingBridge
noncomputable section

variable {L d : ℕ} {γ C c ε : ℝ}

def fair (L d w : ℕ) (γ : ℝ) (U : Gates L d) : (Site L → Bool) → ℝ :=
  push (maskWeight γ) (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w)
    (fillKernel (1/2) S))

theorem fair_tv (L d w : ℕ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    let μ := productHaar (CircuitIndex L d)
    let f := fun A => tv (noisyBorn (depolarizingChannel γ hγ hγ') (circuitState L d (embed A)))
      (fair L d w γ (embed A))
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ retainedError L d w γ := by
  let F := fun U : Gates L d =>
    tv (push (maskWeight γ) (fun S =>
      push (marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1/2) S)))
      (fair L d w γ U)
  have hp (V U : Gates L d) (h : SamePhase V U) : F V = F U := by
    unfold F fair
    rw [born_eq h]
  have hi : Integrable F (circuitHaar (CircuitIndex L d)) := integrable_tv_depol_out w hγ hγ'
  have hh := transfer hi hp 1
  simp only [one_mul] at hh
  intro μ f
  have hf : f = fun A => F (embed A) := by
    funext A
    simp only [f, F, SquareFar.noisyBorn_depolarizing, SquareFar.depol_mask_mixture, circuitBorn]
  rw [hf]
  exact ⟨hh.1, (integral_mono hh.1 (ideal_transfer L d w γ).1
    (fun A => depol_tv_le_retained w hγ hγ' (embed A))).trans_eq (ideal_transfer L d w γ).2⟩

theorem rotated_phase {V U : Gates L d} (h : SamePhase V U) (W : Gates L d) :
    SamePhase (W * V) (W * U) := by
  intro i
  obtain ⟨z,hz,he⟩ := h i
  refine ⟨z,hz,?_⟩
  change (W i).val * (V i).val = z • ((W i).val * (U i).val)
  rw [he, Matrix.mul_smul]

theorem exact_channel_tv (hL : 2 ≤ L) (hd : 2 ≤ d) (N : QubitChannel) (w : ℕ) :
    let μ := productHaar (CircuitIndex L d)
    let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
      (channelSamplerLaw N w (embed A))
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ retainedError L d w (gammaEff N) := by
  let W := absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
    (fun _ => eigenUnitary N)
  let F := fun U : Gates L d =>
    tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
  have hp (V U : Gates L d) (h : SamePhase V U) : F V = F U := by
    have he : bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d V)) =
        bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U)) := by
      rw [circuitState_absorb_singles hL hd, circuitState_absorb_singles hL hd]
      exact born_eq (rotated_phase h W)
    have ho : noisyBorn N (circuitState L d V) = noisyBorn N (circuitState L d U) := by
      funext x
      rw [noisyBorn_eq_readout_push, noisyBorn_eq_readout_push, he]
    simp only [F, channelSamplerLaw, ho, he]
  have hi : Integrable F (circuitHaar (CircuitIndex L d)) := integrable_tv_channel N w
  have hh := transfer hi hp 1
  simp only [one_mul] at hh
  exact ⟨hh.1, hh.2.le.trans (noisyCircuit_tv_reduction hL hd N w hi
    (fun S => integrable_tv_retained (univ \ S) w))⟩

/-- The loss exponent has no prefactor depending on the lattice size. -/
structure Scale (d : ℕ) (C c : ℝ) : Prop where
  large : 1 ≤ C
  pos : 0 < c
  short : ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
    retainedError L d w γ ≤ C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ)))

theorem scale_of_physical {P : Parameters} (h : Physical P d) : ∃ C c, Scale d C c := by
  obtain ⟨C,c,hC,hc,H⟩ := strong_S1 P
  refine ⟨C,c,hC,hc,?_⟩
  intro L w γ hL hw hγ hγ'
  have hw' : 4*w ≤ L := by omega
  simpa only [sites, sq] using H L w γ (retainedError L d w γ)
    ⟨hL, hw', hγ, hγ', unit_bound L d w hγ hγ', h L w γ hL hw' hγ hγ'⟩

theorem Scale.adaptive (h : Scale d C c) (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (z : ℝ) :
    retainedError L d (window L z) γ ≤
      C * (↑(L*L) * exp (-c*⌈z⌉₊) + exp (-c*(↑(L*L)*γ))) := by
  unfold window
  split
  · exact h.short _ _ _ hL ‹_› hγ hγ'
  · simp only [retainedError, maskError_full, mul_zero, sum_const_zero]
    have hC : 0 < C := zero_lt_one.trans_le h.large
    positivity

theorem Scale.precision (h : Scale d C c) (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hε : 0 < ε) (hz : log (4*C/ε)/c ≤ ↑(L*L) * γ) :
    retainedError L d (window L (log (4*C*↑(L*L)/ε)/c)) γ ≤ ε/2 := by
  have hn : (0 : ℝ) < ↑(L*L) := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  exact (h.adaptive hL hγ hγ' _).trans (BandAudit.precision hn h.pos
    (zero_lt_one.trans_le h.large) hε (Nat.le_ceil _) hz)

theorem Scale.finite (h : Scale d C c) (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hε : 0 < ε) (hz : log (4*C/ε)/c ≤ ↑(L*L) * γ) (W : Gates L d) :
    let n := L*L
    let w := window L (log (4*C*n/ε)/c)
    let b := coinBits n ε
    let μ := productHaar (CircuitIndex L d)
    let f := fun A => ∑ S, maskWeight γ S * maskTV L d w b S (W * embed A)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ ε := by
  intro n w b μ f
  have hi : Integrable f μ := integrable_finset_sum _ fun S _ =>
    (mask_integrable L d w b S W).const_mul _
  obtain ⟨hg,he⟩ := shifted_transfer L d w γ W
  have hm := integral_mono hi (hg.add (integrable_const (ε/2)))
    (fun A => weighted_pointwise (Nat.mul_pos hL hL) w hε hγ hγ' (W * embed A))
  refine ⟨hi, hm.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hg (integrable_const _), he]
  have hb : retainedError L d w γ ≤ ε/2 := h.precision hL hγ hγ' hε hz
  simpa [μ] using (show retainedError L d w γ + ε/2 ≤ ε by linarith)

theorem Scale.channel (h : Scale d C c) (hL : 2 ≤ L) (hd : 2 ≤ d)
    (N : QubitChannel) (hε : 0 < ε) (hz : log (4*C/ε)/c ≤ ↑(L*L) * gammaEff N) :
    let n := L*L
    let w := window L (log (4*C*n/ε)/c)
    let b := coinBits n (ε/2)
    let μ := productHaar (CircuitIndex L d)
    let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
      (ReadoutSeeds.law N w b (embed A))
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ ε := by
  intro n w b μ f
  obtain ⟨ha,hb,hh⟩ := lam_bounds N
  obtain ⟨hg,hg',_⟩ := rate_bounds ha hb hh
  obtain ⟨hi,ht⟩ := channel_additive hd hL N w hε
  exact ⟨hi, ht.trans ((add_le_add (h.precision (by omega) hg hg' hε hz) le_rfl).trans_eq
    (add_halves ε))⟩

/-- Absorb fixed multiplicative accuracy losses into one depth constant. -/
theorem log_constant {A : ℝ} (ha : 1 ≤ A) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      log (2*A/ε)/c ≤ K * log (2/ε) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hh := log_nonneg ha
  refine ⟨(1+log A / log 2)/c, by positivity, ?_⟩
  intro ε he he'
  have h2 : log 2 ≤ log (2/ε) :=
    log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have h : log A ≤ log A / log 2 * log (2/ε) := by
    have hx := mul_le_mul_of_nonneg_left h2 (div_nonneg hh hp.le)
    rwa [div_mul_cancel₀ _ hp.ne'] at hx
  rw [show 2*A/ε = A*(2/ε) by ring, log_mul (by linarith) (by positivity),
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) hc.le

theorem Scale.sampling_constant (h : Scale d C c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      log (4*C/ε)/c ≤ K * log (2/ε) := by
  obtain ⟨K,hK,hk⟩ := log_constant (A := 2*C) (by linarith [h.large]) h.pos
  refine ⟨K,hK,?_⟩
  rwa [show 4*C = 2*(2*C) by ring]

end
end Paper.SharpModel
