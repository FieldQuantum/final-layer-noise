import Paper
import Unconditional

/-! Type regression tests. Keep these statements separate from the proofs. A new
premise or weakened conclusion at a public entry point should fail this file. -/
set_option autoImplicit false
namespace Audit
open Finset Real MeasureTheory FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.MainTheorems
open Paper.AdaptiveWindow Paper.FixedCount Paper.FinitePrecision Paper.IntegerQuery Paper.Consequences

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 →
        let n := L * L
        let retainedErr :=
          ∫ U, (∑ S : Finset (Site L), maskWeight γ S *
            tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
               (rowSampler (circuitBorn L d U) (univ \ S) w))
          ∂circuitHaar (Fin (circuitEdges L d).length)
        let depolOutErr :=
          ∫ U, tv
            (push (fun S : Finset (Site L) => maskWeight γ S)
              (fun S => push (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S)) (fillKernel (1 / 2) S)))
            (push (fun S : Finset (Site L) => maskWeight γ S)
              (fun S => push (rowSampler (circuitBorn L d U) (univ \ S) w) (fillKernel (1 / 2) S)))
          ∂circuitHaar (Fin (circuitEdges L d).length)
        depolOutErr ≤ retainedErr ∧
        retainedErr ≤ C * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * γ))) ∧
        (∀ ε : ℝ, 2 ≤ (n : ℝ) → 0 < ε → ε ≤ 1 →
          K * log ((n : ℝ) / ε) ≤ (w : ℝ) → K * log ((n : ℝ) / ε) ≤ (n : ℝ) * γ →
          retainedErr ≤ ε / 2) :=
  concrete_theorem1_retained

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c K : ℝ, 0 < C ∧ 0 < c ∧ 0 < K ∧
      ∀ (N : QubitChannel) (L w : ℕ), 2 ≤ L → w ≤ L / 4 →
        let n := L * L
        let channelErr :=
          ∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
          ∂circuitHaar (Fin (circuitEdges L d).length)
        (applyChannel N 1 ≠ 1 → 0 < gammaEff N) ∧
        channelErr ≤ C * (n : ℝ) ^ 3 * (exp (-c * (w : ℝ)) + exp (-c * ((n : ℝ) * gammaEff N))) ∧
        (∀ ε : ℝ, 2 ≤ (n : ℝ) → 0 < ε → ε ≤ 1 →
          K * log ((n : ℝ) / ε) ≤ (w : ℝ) → K * log ((n : ℝ) / ε) ≤ (n : ℝ) * gammaEff N →
          channelErr ≤ ε / 2) :=
  concrete_theorem2_channel

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (N : QubitChannel), applyChannel N 1 ≠ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let w := ⌈K * log (↑(L * L) / ε)⌉₊
          let b := coinBits (L * L) ε
          1 ≤ w ∧ w ≤ L / 4 ∧
            (∫ U, tv (noisyBorn N (circuitState L d U)) (dyadicChannel N w b U)
              ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε :=
  eventual_nonunital

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L k : ℕ) (ε : ℝ), 2 ≤ L * L → k ≤ L * L → 0 < ε → ε ≤ 1 →
        let n := L * L
        let δ := ε / (↑n + 1)
        let z := K * log (↑n * (↑n + 1) / ε)
        let f := maskTV L d (window L z) (coinBits n δ)
        let μ := circuitHaar (Fin (circuitEdges L d).length)
        z ≤ k →
        uniformMean k (fun S => ∫ U, f S U ∂μ) ≤ ε ∧
          ∀ t : ℝ, 0 < t → uniformMean k (fun S => μ.real {U | t ≤ f S U}) ≤ ε / t :=
  concrete_fixed_count

/-- Check the finite experiment directly, without going through a probability alias. -/
example {L d : ℕ} (U : Gates L d) (T : Finset (Site L)) (w m b : ℕ) (z : ↥T → Bool) :
    ((univ.filter fun seed => output U T w m b seed = z).card : ℝ) /
      Fintype.card (↥T → Fin (2 ^ b)) = (Paper.GatePrecision.rule U m b).law T w z :=
  output_law U T w m b z

example (u v : ℝ) (hu : u ≤ 0) (hv : v ≤ 0) :
    Paper.FinitePrecision.normalize u v = 1 / 2 := by
  simp [Paper.FinitePrecision.normalize, max_eq_left hu, max_eq_left hv]

example {L : ℕ} (q : WindowRule L) (w : ℕ) (z : ↥(∅ : Finset (Site L)) → Bool) :
    q.law ∅ w z = 1 := by simp [WindowRule.law]

example (n : ℕ) : 1 ≤ ((n : ℝ) + 1) * countMass n 0 0 :=
  mode_mass (by norm_num) (by norm_num) (Nat.zero_le _) (by simp)

example (n : ℕ) : 1 ≤ ((n : ℝ) + 1) * countMass n 1 n :=
  mode_mass (by norm_num) le_rfl le_rfl (by simp)

example : tickets 5 0 0 = 16 ∧ tickets 5 1 2 = 10 ∧ tickets 5 1 0 = 32 := by decide

-- The historical failure and repaired witness at the very same parameters.
example : ¬ Nonempty (MarkedSweep 2 1) :=
  Paper.VacuityAudit.markedSweep_false le_rfl le_rfl

example : Nonempty (Paper.FixedInterfaces.StrictMarkedSweep 2 1) :=
  Paper.FixedInterfaces.strictMarkedSweep_inhabited (by decide) (by decide)

example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (N : QubitChannel), applyChannel N 1 ≠ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let w := ⌈K * log (↑(L * L) / (ε / 2))⌉₊
          let b := coinBits (L * L) (ε / 2)
          let μ := circuitHaar (Fin (circuitEdges L d).length)
          1 ≤ w ∧ w ≤ L / 4 ∧ Integrable ((fun U : Gates L d => tv (noisyBorn N (circuitState L d U))
              (fill (down b (gammaEff N)) (down b (fillBias N))
                (seedLaw (Paper.FinitePrecision.rotated N U) w (L * L + b) b)))) μ ∧
            (∫ U, (fun U : Gates L d => tv (noisyBorn N (circuitState L d U))
              (fill (down b (gammaEff N)) (down b (fillBias N))
                (seedLaw (Paper.FinitePrecision.rotated N U) w (L * L + b) b))) U ∂μ) ≤ ε :=
  Paper.Readout.finite_nonunital

end Audit

-- Check the independent repair at the historical failure point and fix the depth bound.
namespace FinalLayer.Repaired
open Finset Real MeasureTheory

example (loss : ℝ) : ¬ FinalLayer.LayerInput 0 loss 1 :=
  Paper.VacuityAudit.layerInput_zero_false

example (loss : ℝ) : LayerInput 0 loss 1 := layerInput_zero_inhabited loss

example : Nonempty (Round (grid 2)) := round_grid2_inhabited

example : depthThreshold = (10 ^ 32) ^ 4 := rfl

-- Exercise the exported names with the statements from 370a241.
example {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ c C K_w : ℝ, 0 < c ∧ 0 < C ∧ 0 < K_w ∧
    ∀ (L w : ℕ) (γ q : ℝ), 2 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 → 0 ≤ q → q ≤ 1 →
      let n : ℝ := (L * L : ℕ)
      let err := ∫ u : CircuitSpace L d,
        ∑ S : Finset (Site L), maskWeight γ S * tv (marginalBorn (univ \ S) u) (winLaw u S w)
        ∂circuitMeasure L d
      (∫ u : CircuitSpace L d, tv (noisyOutput u γ q) (winNoisyOutput u γ q w) ∂circuitMeasure L d) ≤ err ∧
      err ≤ C * n ^ 3 * (exp (-c * w) + exp (-c * (n * γ))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → K_w * log (n / ε) ≤ w → K_w * log (n / ε) ≤ n * γ → err ≤ ε / 2 :=
  FinalLayer.unconditional_retained_and_fill hd

example {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ c C K_w : ℝ, 0 < c ∧ 0 < C ∧ 0 < K_w ∧
    ∀ (L w : ℕ) (γ : ℝ), 2 ≤ L → w ≤ L / 4 → 0 ≤ γ → γ ≤ 1 →
      let n : ℝ := (L * L : ℕ)
      let err := ∫ u : CircuitSpace L d,
        tv (depolarizedOutput u γ) (winNoisyOutput u γ (1 / 2) w) ∂circuitMeasure L d
      err ≤ C * n ^ 3 * (exp (-c * w) + exp (-c * (n * γ))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → K_w * log (n / ε) ≤ w → K_w * log (n / ε) ≤ n * γ → err ≤ ε / 2 :=
  FinalLayer.unconditional_depolarized_sampling hd

example {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ c C K_w : ℝ, 0 < c ∧ 0 < C ∧ 0 < K_w ∧
    ∀ (N : QubitChannel) (L w : ℕ), 2 ≤ L → w ≤ L / 4 →
      let n : ℝ := (L * L : ℕ)
      let γ : ℝ := N.effRate
      let err := ∫ u : CircuitSpace L d,
        tv (channelOutput N u) (winChannelOutput N u w) ∂circuitMeasure L d
      (0 ≤ γ ∧ γ ≤ 1) ∧
      (¬ N.IsUnital → 0 < γ) ∧
      err ≤ C * n ^ 3 * (exp (-c * w) + exp (-c * (n * γ))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → K_w * log (n / ε) ≤ w → K_w * log (n / ε) ≤ n * γ → err ≤ ε / 2 :=
  FinalLayer.unconditional_channel_sampling hd

example {d : ℕ} (hd : depthThreshold ≤ d) :
    ∃ K_w : ℝ, 0 < K_w ∧
    ∀ (N : QubitChannel) (L w : ℕ) (ε e_clip e_draws e_povm : ℝ),
      2 ≤ L → w ≤ L / 4 → 0 < ε → ε ≤ 1 →
      K_w * log (((L * L : ℕ) : ℝ) / ε) ≤ w →
      K_w * log (((L * L : ℕ) : ℝ) / ε) ≤ ((L * L : ℕ) : ℝ) * N.effRate →
      e_clip ≤ ε / 16 → e_draws ≤ 3 * ε / 16 → e_povm ≤ ε / 8 →
      (∫ u : CircuitSpace L d, tv (channelOutput N u) (winChannelOutput N u w) ∂circuitMeasure L d) +
        e_clip + e_draws + e_povm < ε :=
  FinalLayer.unconditional_finite_precision_budget hd

end FinalLayer.Repaired

namespace ArxivContracts
open Real Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.AdaptiveWindow
open Paper.FinitePrecision Paper.SpecialHaar Paper.Consequences Paper.FixedCount
open Paper.ProductEffects Paper.ProductSampler Paper.ObservableMean

-- Fixed cycle, Fig. 1a, read with a zero-based origin at the top left.
example (L : ℕ) :
    matchingEdges L 0 = horizMatching L 0 ∧ matchingEdges L 1 = horizMatching L 1 ∧
    matchingEdges L 2 = vertMatching L 1 ∧ matchingEdges L 3 = vertMatching L 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

example : gateSU.IsHaarMeasure ∧ IsProbabilityMeasure gateSU := gateSU_haar
example (ι : Type) [Fintype ι] : ∀ᵐ U ∂circuitSU ι, ∀ j, (U j).val.det = 1 :=
  circuitSU_det ι

example (L : ℕ) (z : ℝ) : window L z = if ⌈z⌉₊ ≤ L/4 then ⌈z⌉₊ else L := rfl

-- Methods Eq. (11a). No size factor on the second exponential.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (L w : ℕ) (γ : ℝ), 2 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
      (∫ U, (∑ S : Finset (Site L), maskWeight γ S *
        tv (Paper.Sampler.marginalDist (circuitBorn L d U) (univ \ S))
           (rowSampler (circuitBorn L d U) (univ \ S) w))
        ∂circuitSU (Fin (circuitEdges L d).length)) ≤
        C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ))) :=
  Paper.SpecialRefined.refined

-- Both bounds with identical depth constants, including fair filling.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (L w : ℕ) (γ : ℝ), 2 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
      let n : ℝ := ↑(L*L)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      let E := ∫ U, Paper.SpecialRefined.retainedTV L d w γ U ∂μ
      let sharp := C * (n * exp (-c*w) + exp (-c*(n*γ)))
      Integrable (Paper.SpecialRefined.filledTV L d w γ) μ ∧ Integrable (Paper.SpecialRefined.retainedTV L d w γ) μ ∧
      (∫ U, Paper.SpecialRefined.filledTV L d w γ U ∂μ) ≤ E ∧ E ≤ sharp ∧
      sharp ≤ C * n^3 * (exp (-c*w) + exp (-c*(n*γ))) :=
  Paper.ArxivBounds.both

-- Theorem 2. TV of the actual readout law after dyadic rounding.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1), K * log (2/ε) ≤ ↑(L*L) * γ →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      let N := depolarizingChannel γ hg hg'
      Integrable (Paper.Readout.error L d N w b) μ ∧ (∫ U, tv (noisyBorn N (circuitState L d U)) (Paper.Readout.channel N w b U) ∂μ) ≤ ε :=
  Paper.ArxivTwo.depolarizing

-- Fixed accuracy. Witnesses on the short branch for all sufficiently large grids.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let n : ℝ := ↑(L*L)
      let γ := K * log (2/ε) / n
      let w := ⌈K * log (2*n/ε)⌉₊
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      2 ≤ L ∧ 0 < γ ∧ n * γ = K * log (2/ε) ∧ 1 ≤ w ∧ w ≤ L/4 ∧
      (∑ S : Finset (Site L), maskWeight γ S * (S.card : ℝ)) = K * log (2/ε) ∧
      (∑ S : Finset (Site L), maskWeight (down b γ) S * (S.card : ℝ)) ≤ K * log (2/ε) ∧
      ∃ h0 : 0 ≤ γ, ∃ h1 : γ ≤ 1,
        let N := depolarizingChannel γ h0 h1
        Integrable (Paper.Readout.error L d N w b) μ ∧ (∫ U, Paper.Readout.error L d N w b U ∂μ) ≤ ε :=
  Paper.ArxivTwo.constant_count

-- Corollary on uniform fixed-size masks. Probability is joint in the mask and circuit.
example :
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
        1 - (n : ℝ) ^ (-b) ≤ uniformMean k (fun S => ν.real {U | f S U ≤ (n : ℝ) ^ (-a)}) :=
  Paper.SpecialMarginal.marginals

-- Corollary on homogeneous readout.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
      K * log (2/ε) ≤ ↑(L*L) * gammaEff N →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      Integrable (Paper.Readout.error L d N w b) μ ∧ (∫ U, Paper.Readout.error L d N w b U ∂μ) ≤ ε :=
  Paper.ArxivTwo.channel

-- Fixed nonunital channel and any positive real exponent.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ N : QubitChannel, applyChannel N 1 ≠ 1 → ∀ a : ℝ, 0 < a →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let n : ℝ := ↑(L * L)
          let ε := n ^ (-a)
          let w := ⌈K * log (2*n/ε)⌉₊
          let b := coinBits (L * L) (ε/2)
          let μ := circuitSU (Fin (circuitEdges L d).length)
          K * log (2/ε) ≤ n * gammaEff N ∧ 1 ≤ w ∧ w ≤ L/4 ∧
            Integrable (Paper.Readout.error L d N w b) μ ∧ (∫ U, Paper.Readout.error L d N w b U ∂μ) ≤ ε :=
  Paper.SpecialNonunital.inverse_polynomial

-- Product bases and site-dependent channels.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (hL : 2 ≤ L) (N : Site L → QubitChannel) (W : Site L → Gate Qubit)
        (ε : ℝ), 0 < ε → ε ≤ 1 →
      let M := fun i => postRotate (N i) (W i)
      let g := minRate M
      K * log (2/ε) ≤ ↑(L*L) * g →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      ∃ hd : 2 ≤ d,
      let F := fun U => tv (target M U) (sampler M hL hd g w b U)
      Integrable F μ ∧ (∫ U, F U ∂μ) ≤ ε :=
  Paper.ProductSampler.sampling

-- Mean absolute error, exact and approximate function values.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (hL : 2 ≤ L) (W : Site L → Gate Qubit) (ε γ : ℝ),
      0 < ε → ε ≤ 1 → ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1),
      3*K * log (2/ε) ≤ ↑(L*L) * γ →
      ∀ f : (Site L → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
      let δ := ε/3
      let M := fun i => postRotate (depolarizingChannel γ hg hg') (W i)
      let w := window L (K * log (2 * ↑(L*L) / δ))
      let b := coinBits (L*L) (δ/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      ∃ hd : 2 ≤ d,
      let p := target (d:=d) M
      let q := sampler M hL hd γ w b
      let F := fun U => mae ⌈1/δ^2⌉₊ (p U) (q U) f
      Integrable F μ ∧ (∫ U, F U ∂μ) ≤ ε ∧
        ∀ f' : (Site L → Bool) → ℝ, (∀ x, |f' x - f x| ≤ δ/2) →
        let G := fun U => roundedMAE ⌈4/δ^2⌉₊ (p U) (q U) f f'
        Integrable G μ ∧ (∫ U, G U ∂μ) ≤ ε :=
  Paper.ArxivObservable.diagonal

open scoped Matrix.L2OpNorm Kronecker
open Paper.PairedParity

-- Two halves may carry arbitrary operators, including nondiagonal ones.
example {m r : ℕ} (P Q : Fin r → Half m)
    (he : ‖observable m - ∑ k, P k ⊗ₖ Q k‖ ≤ 1/2) :
    3/4 * (2 : ℝ)^m ≤ (r : ℝ) :=
  Paper.PairedParity.half_error P Q he

end ArxivContracts

namespace ColumnContracts
open Real Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.FinitePrecision Paper.SpecialHaar
open Paper.ColumnReadout Paper.ColumnParameters Paper.ColumnPrecision Paper.ColumnOracle
open Paper.IntegerQuery Paper.ColumnPack Paper.ChannelsConcrete

-- Both components of a query. Keep the original numerator on the right.
example {L H : ℕ} (gs : List (WordGate L)) (h : Fits gs H) (M : ℕ)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) (s : Bool) :
    (Paper.ColumnContract.run H M gs A i x s).val = (numerator gs A i x s : GaussianInt) :=
  Paper.ColumnContract.run_eq h M A i x s

-- The bit transfer refines the actual shared word tables and their charge.
example {α : Type} [Inhabited α] [DecidableEq α] (k : ℕ) (xs : List α)
    (L : ℕ) (f : Paper.ColumnDP.Factor α) (M : ℕ)
    (hk : (Paper.ColumnDP.execute xs L f M).peak ≤ 2^k) :
    (Paper.ColumnRefine.execute k xs L f M).val = (Paper.ColumnDP.execute xs L f M).val ∧
    (Paper.ColumnRefine.execute k xs L f M).ops ≤
      (Paper.ColumnDP.execute xs L f M).ops * (16 * (100 * (2*k+4+2)^2)) :=
  Paper.ColumnRefine.refine_execute k xs L f M hk

-- Hold the tolerance and integer schedule fixed before varying the
-- lattice, rate, approximate answers and seeds. Expand the input error,
-- total time and true output law independently of the top-level wrappers.
example :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ t : ℕ, 0 < (t:ℝ)/log 2 ∧
      ∀ A r : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ m : ℕ, ε/2 ≤ 1/2^m ∧ 1/2^m ≤ ε ∧
      ∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1),
      3 * ((t:ℝ)/log 2) * log (2/ε) ≤ ↑(L*L) * γ →
      let b := Nat.log2 (L*L) + 1 + m + 3
      let p := L*L + 1 + 6*(d*(L*L)) + (L*L+b)
      Fintype.card (Seeds L b) = 2^(3*(L*L)*b) ∧
      (∃ (E : Encoder) (y : ℤ), Measurable E ∧ Accurate p E ∧
        |(y:ℝ)/2^(b+1)-γ| ≤ 1/2^(b+1)) ∧
      ∀ (E : Encoder) (y : ℤ), Measurable E →
        (∀ (G : Gate EdgeSpace) (u v : EdgeSpace),
          |((E G u v).1 : ℝ)/2^(p+2) - (G.val u v).re| ≤ 1/2^(p+2) ∧
          |((E G u v).2 : ℝ)/2^(p+2) - (G.val u v).im| ≤ 1/2^(p+2)) →
        |(y:ℝ)/2^(b+1)-γ| ≤ 1/2^(b+1) →
        (∀ (U : Gates L d) (a : Seeds L b),
          ((↑(Paper.ColumnTime.queryBill A r d b (coded E U) +
            (Paper.ColumnProgram.sample t d m (coded E U) y a).ops)) : ℝ) ≤ C * (↑(L*L)/ε)^q) ∧
        let μ := circuitSU (Fin (circuitEdges L d).length)
        let f := fun U : Gates L d =>
          tv (noisyBorn (depolarizingChannel γ hg hg') (circuitState L d U))
            (prob (fun a : Seeds L b => (Paper.ColumnProgram.sample t d m (coded E U) y a).val))
        Integrable f μ ∧ (∫ U, f U ∂μ) ≤ ε :=
  Paper.ColumnTheorem.polynomial_time

end ColumnContracts
