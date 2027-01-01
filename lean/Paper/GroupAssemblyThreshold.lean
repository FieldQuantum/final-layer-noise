import Paper.LiteralScale
import Paper.DepthProofThreshold

/-!
# S5 at the explicit matching depth

One pair of constants covers every phase, cyclic schedule and fixed channel.
For the standard ordering the same constants also give the finite-seed
bound with the specified logarithmic window or exact full-history fallback.
-/

set_option autoImplicit false
namespace Paper.GroupAssembly
open Real MeasureTheory FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.CycleCircuit
open Paper.SpecialUnitary (productHaar embed)
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {d : ℕ}

theorem standard_scale (hd : 550 ≤ d) : ∃ C c, SharpModel.Scale d C c :=
  standard_scale_of_oneCopy hd (DepthProof.shellInput standard_cyclic hd)

theorem standard_physical (hd : 550 ≤ d) : ∃ P, BandConsequences.Physical P d :=
  standard_physical_of_oneCopy hd (DepthProof.shellInput standard_cyclic hd)

theorem channel_threshold (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      (∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ (L w : ℕ) (N : QubitChannel), 1 ≤ L → w ≤ L/4 →
        let μ := productHaar (Index σ L d)
        let f := fun A => tv (noisyBorn N (state σ L d (embed A)))
          (channelLaw w N (state σ L d (embed A)))
        let n : ℝ := ↑(L*L)
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤
          C * (n * exp (-c*w) + exp (-c*(n*gammaEff N)))) ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ), 2 ≤ L → 0 < ε →
        let n : ℝ := ↑(L*L)
        let w := AdaptiveWindow.window L (log (4*C*n/ε)/c)
        let b := FinitePrecision.coinBits (L*L) (ε/2)
        let μ := productHaar (Fin (circuitEdges L d).length)
        let f := fun A => tv (noisyBorn N (circuitState L d (embed A)))
          (ReadoutSeeds.law N w b (embed A))
        log (4*C/ε)/c ≤ n * gammaEff N →
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ ε := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  refine ⟨C,c,hC,hc,?_,?_⟩
  · intro σ hσ L w N hL hw
    exact (H hσ).channel hσ (by omega) hL hw N
  · intro L N ε hL hε n w b μ f hbudget
    exact (H standard_cyclic).to_standard.channel hL (by omega) N hε hbudget

end
end Paper.GroupAssembly
