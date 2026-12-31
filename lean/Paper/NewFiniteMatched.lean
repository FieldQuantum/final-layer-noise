import Paper.NewFiniteCancellation
import Paper.GroupAssemblyOutput
import Paper.SquareFarExpansion

/-!
# SM S11. What matched effective rates imply

For exact Haar averages the retained TV in the effect eigenbasis is
identical at identical replacement rates. Averages of sampled records need
not be equal. In the mixed-output TV the difference between equally strong
channels is exactly the reversed difference of their cancellation terms.
-/

set_option autoImplicit false
namespace Paper.NewFinite.Matched
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.CycleCircuit
open Paper.SpecialUnitary (productHaar embed)
open Paper.DepthGeometry (Cyclic)
open Paper.GroupAssembly (channelLaw channel_rates channel_target exact_channel_tv_large)
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ}

def rotated (N : QubitChannel) (ψ : State (Site L)) :=
  bornProb (applyAllSingles (fun _ => eigenUnitary N) ψ)

def kept (w : ℕ) (N : QubitChannel) (ψ : State (Site L)) : ℝ :=
  ∑ S : Finset (Site L), maskWeight (gammaEff N) S *
    tv (marginalDist (rotated N ψ) (univ \ S)) (rowSampler (rotated N ψ) (univ \ S) w)

def full (w : ℕ) (N : QubitChannel) (ψ : State (Site L)) : ℝ :=
  tv (noisyBorn N ψ) (channelLaw w N ψ)

def loss (w : ℕ) (N : QubitChannel) (ψ : State (Site L)) : ℝ :=
  overlap (maskWeight (I := Site L) (gammaEff N))
    (fun S => push (marginalDist (rotated N ψ) (univ \ S)) (fillKernel (fillBias N) S))
    (fun S => push (rowSampler (rotated N ψ) (univ \ S) w) (fillKernel (fillBias N) S))

theorem split (w : ℕ) (N : QubitChannel) (ψ : State (Site L)) :
    kept w N ψ = full w N ψ + loss w N ψ := by
  obtain ⟨h₀,h₁,hq,hq'⟩ := channel_rates N
  have hm (S : Finset (Site L)) : 0 ≤ maskWeight (gammaEff N) S :=
    mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _)
  have h := hidden_index hm
    (fun S => push (marginalDist (rotated N ψ) (univ \ S)) (fillKernel (fillBias N) S))
    (fun S => push (rowSampler (rotated N ψ) (univ \ S) w) (fillKernel (fillBias N) S))
  simp_rw [SquareFar.tv_fill_eq hq hq'] at h
  rw [full,channel_target]
  exact h

theorem mean_kept (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (w : ℕ) (N : QubitChannel) :
    let ν := productHaar (Index σ L d)
    let f := fun A => kept w N (state σ L d (embed A))
    Integrable f ν ∧ (∫ A, f A ∂ν) = retainedError σ L d w (gammaEff N) := by
  let W := absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd)
    (fun _ => eigenUnitary N)
  have h (U : Gates σ L d) :
      rotated N (state σ L d U) = born σ L d (W * U) := by
    unfold rotated born
    rw [state_absorb_singles hσ hL hd]
    rfl
  simpa only [kept,h,retainedTV] using shifted_transfer σ L d w (gammaEff N) W

private theorem mean_full_loss (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (w : ℕ)
    (N : QubitChannel) :
    let ν := productHaar (Index σ L d)
    let ψ := fun A => state σ L d (embed A)
    let out := fun A => full w N (ψ A)
    let gap := fun A => loss w N (ψ A)
    Integrable out ν ∧ Integrable gap ν ∧
    (∫ A, out A ∂ν) + (∫ A, gap A ∂ν) = retainedError σ L d w (gammaEff N) := by
  intro ν ψ out gap
  have ho : Integrable out ν := (exact_channel_tv_large hσ hL hd N w).1
  obtain ⟨hi,he⟩ := mean_kept hσ hL hd w N
  have hg : gap = fun A => kept w N (ψ A) - out A := by
    funext A
    rw [split]
    exact (add_sub_cancel_left _ _).symm
  refine ⟨ho,hg.symm ▸ hi.sub ho,?_⟩
  rw [hg,integral_sub hi ho,add_sub_cancel]
  exact he

/-- The mean curve for retained strings has a single value at each
effective rate. This conclusion has no threshold on the window size. -/
theorem equal_rates (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (w : ℕ)
    (N M : QubitChannel) (h : gammaEff N = gammaEff M) :
    let ν := productHaar (Index σ L d)
    let ψ := fun A => state σ L d (embed A)
    (∫ A, kept w N (ψ A) ∂ν) = (∫ A, kept w M (ψ A) ∂ν) ∧
    (∫ A, full w N (ψ A) ∂ν) - (∫ A, full w M (ψ A) ∂ν) =
      (∫ A, loss w M (ψ A) ∂ν) - (∫ A, loss w N (ψ A) ∂ν) := by
  intro ν ψ
  constructor
  · exact (mean_kept hσ hL hd w N).2.trans
      ((congrArg (retainedError σ L d w) h).trans (mean_kept hσ hL hd w M).2.symm)
  · have he := (mean_full_loss hσ hL hd w N).2.2.trans
      ((congrArg (retainedError σ L d w) h).trans (mean_full_loss hσ hL hd w M).2.2.symm)
    exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))

end
end Paper.NewFinite.Matched
