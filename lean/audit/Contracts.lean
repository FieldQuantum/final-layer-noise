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
