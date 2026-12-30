import Paper.DepthGeometryPeriods
import Paper.DepthProofRecord
import Paper.DepthProofWitness
import Paper.ShellJointOne
import Paper.GroupAssemblyOutput

/-!
# Sufficient depth for the row sampler

For every cyclic ordering and phase of the four matchings, a depth of
at least 550 individual layers gives the shell estimates, the physical
two-point bound, and the retained and filled total-variation estimates.
Both scalar constants are chosen uniformly over all these schedules.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Finset Real MeasureTheory Paper.Circuit Paper.ShellTransfer
open Paper.CycleCircuit Paper.SpecialUnitary Paper.GroupAssembly
open Paper.Sampler Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
open scoped Classical
noncomputable section

variable {L N K ℓ d : ℕ} {σ : ℕ → Fin 4}

open Paper.DepthGeometry Paper.ShellCut Paper.ShellJoint


theorem record_price (P : Partition L (N*K) ℓ) (hd : 550 ≤ d)
    (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ) (hN : 3 ≤ N)
    (hσ : Cyclic σ) (hfinal : NoSplit P (σ (d-1))) :
    RecordPrice σ P d := by
  intro v hv A hA _ Z hZ ξ hξ
  exact price_of_periods hσ hd hℓ hK hfinal hv hA hξ
    (fun _ _ hnq => record_periods P hd hℓ hK hN hσ hv hA hZ hξ hnq)

theorem one_copy (hσ : Cyclic σ) (hd : 550 ≤ d) (hN : 3 ≤ blocks L d)
    (P : Tiling L d) (hfinal : NoSplit P (σ (d-1))) : OneCopyEstimate σ P :=
  oneCopy_of_price hσ hd hN (record_price P hd rfl rfl hN hσ hfinal)

theorem joint_shells (hσ : Cyclic σ) (hd : 550 ≤ d) (hN : 3 ≤ blocks L d)
    (P : Tiling L d) (hfinal : NoSplit P (σ (d-1))) : JointEstimate σ P :=
  joint_of_oneCopy σ hd P (one_copy hσ hd hN P hfinal)

theorem shellInput (hσ : Cyclic σ) (hd : 550 ≤ d) : ShellInput σ d := by
  intro L hL P hfinal
  have := enough_blocks hd hL
  exact one_copy hσ hd (by omega) P hfinal


theorem pairs (hσ : Cyclic σ) (hd : 550 ≤ d) :
    Pairs σ d (groupSide d) (3*cells d*(ell d+1)*(ell d+1)) :=
  pairs_of_oneCopy hd (shellInput hσ hd)

/-- Both the spin covariance and the conditional probability increment
for independent special-unitary gates in arbitrary fixed product bases. -/
theorem absolute_pair (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hN : 3 ≤ blocks L d) (P : Tiling L d) (hfinal : NoSplit P (σ (d-1)))
    (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (A : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hA : A ⊆ grid (groups L d))
    (hu : unread (groupOf P) (insert i (insert j F)) A) (hs : separate A) :
    let R := blockGap (groupOf P i) (groupOf P j)
    let H := holeFactor (groups L d) R A.card
    specialCov σ L d W F i j ≤ 144 * H ∧ specialDelta σ L d W F i j ≤ 72 * H := by
  have hp := pairEstimate σ hd P (joint_shells hσ hd hN P hfinal)
  have he : GroupOrder.blockOf (asPartition hd P) = groupOf P :=
    funext (blockOf_eq_groupOf hd P)
  rw [← he] at hu ⊢
  exact special_hole_grouped hσ (by omega) hp W F i j A hij hi hj hA hu hs

theorem uniform_scale (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Scale σ d C c := by
  obtain ⟨C,c,hC,hc,H⟩ := uniform_scale_of_oneCopy hd
  exact ⟨C,c,hC,hc,fun hσ => H hσ (shellInput hσ hd)⟩


/-- The retained and filled bounds with the same constants. Each total
variation distance is formed at a fixed circuit before the circuit average. -/
theorem retained (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1),
        let μ := productHaar (Index σ L d)
        let f := fun A => retainedTV σ L d w γ (embed A)
        let g := fun A => tv (noisyBorn (depolarizingChannel γ hγ hγ')
          (state σ L d (embed A))) (fillLaw w γ (1/2) (born σ L d (embed A)))
        let n : ℝ := ↑(L*L)
        let B := C * (n * exp (-c*w) + exp (-c*(n*γ)))
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ B ∧ Integrable g μ ∧ (∫ A, g A ∂μ) ≤ B := by
  obtain ⟨C,c,hC,hc,H⟩ := uniform_scale hd
  refine ⟨C,c,hC,hc,?_⟩
  intro σ hσ L w γ hL hw hγ hγ'
  obtain ⟨hi,hr⟩ := (H hσ).retained_ideal L w γ hL hw hγ hγ'
  obtain ⟨hj,hf⟩ := fair_tv σ L d w hγ hγ'
  exact ⟨hi,hr,hj,hf.trans ((H hσ).short L w γ hL hw hγ hγ')⟩

end
end Paper.DepthProof
