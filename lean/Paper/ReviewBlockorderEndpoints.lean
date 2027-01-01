import Paper.ReviewBlockorderZero

/-!
# Both endpoints of the spectral mixture on a mixed input

At zero rate the bias can be set independently at every site.  At rate
one every product basis gives the same distribution of independent
replacement bits.  The identity holds for entangled inputs.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Matrix Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.Heterogeneous (productKernel localKernel)
open Paper.NoiseContent (rotatedLaw measured_product rotated_total)
open Paper.BasisTrace (noisyState)
open scoped Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Mat (Config I)} {N : QubitChannel}

theorem zero_bias_free (hg : gammaEff N = 0) (hρ : ρ.PosSemidef) (q : I → ℝ) :
    NoiseContent.measured (noisyState (fun _ => N) ρ) =
      push (rotatedLaw (fun _ => eigenUnitary N) ρ)
        (productKernel (fun _ => gammaEff N) q) := by
  rw [measured_product _ hρ]
  funext x
  simp only [push,productKernel,localKernel,hg,zero_mul]

theorem zero_exact (hg : gammaEff N = 0) (hρ : ρ.PosSemidef) :
    NoiseContent.measured (noisyState (fun _ => N) ρ) =
      rotatedLaw (fun _ => eigenUnitary N) ρ := by
  funext x
  rw [measured_product _ hρ,push]
  simp [productKernel,localKernel,hg,Fintype.prod_ite_zero,funext_iff.symm]

theorem unit_coins (hg : gammaEff N = 1) (ht : ρ.trace = 1) (W : I → Gate Qubit)
    (x : I → Bool) :
    push (rotatedLaw W ρ) (productKernel (fun _ => gammaEff N) (fun _ => fillBias N)) x =
      ∏ i, bit (fillBias N) (x i) := by
  simp only [push,productKernel,localKernel,hg,one_mul,sub_self,zero_mul,add_zero]
  rw [← sum_mul,rotated_total W ht,one_mul]

theorem unit_basis_free (hg : gammaEff N = 1) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (W : I → Gate Qubit) :
    NoiseContent.measured (noisyState (fun _ => N) ρ) =
      push (rotatedLaw W ρ) (productKernel (fun _ => gammaEff N) (fun _ => fillBias N)) := by
  funext x
  rw [measured_product _ hρ,unit_coins hg ht,unit_coins hg ht]

end Paper.ReviewBlockorder
