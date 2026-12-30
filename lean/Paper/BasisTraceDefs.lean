import Paper.ChannelsConcrete

/-!
# A local measurement basis after the physical channel

Compose the Kraus representation with a unitary on the output wire.
This operation acts on the state after the channel, and its adjoint sends
the computational projectors to precisely the effects in SM S7.
-/

set_option autoImplicit false
namespace Paper.BasisTrace
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
noncomputable section

/-- Rotate the physical output qubit before computational readout. -/
def rotateChannel (N : QubitChannel) (V : Gate Qubit) : QubitChannel where
  k := N.k
  kraus a := V.val * N.kraus a
  tp := by
    refine Eq.trans ?_ N.tp
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.star_mul, mul_assoc, ← mul_assoc (star V.val), V.prop.1, one_mul]

/-- Each wire can use a different channel and output unitary. -/
def rotated {I : Type} (M : I → QubitChannel) (V : I → Gate Qubit) : I → QubitChannel :=
  fun i => rotateChannel (M i) (V i)

theorem apply_rotateChannel (N : QubitChannel) (V : Gate Qubit) (ρ : Mat Qubit) :
    applyChannel (rotateChannel N V) ρ = V.val * applyChannel N ρ * star V.val := by
  unfold applyChannel
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [rotateChannel, Matrix.star_mul, mul_assoc]

theorem adjoint_rotateChannel (N : QubitChannel) (V : Gate Qubit) (A : Mat Qubit) :
    adjointChannel (rotateChannel N V) A = adjointChannel N (star V.val * A * V.val) := by
  unfold adjointChannel
  refine sum_congr rfl fun a _ => ?_
  simp only [rotateChannel, Matrix.star_mul, mul_assoc]

theorem effect0_rotateChannel (N : QubitChannel) (V : Gate Qubit) :
    effect0 (rotateChannel N V) = adjointChannel N (star V.val * proj0 * V.val) :=
  adjoint_rotateChannel N V proj0

theorem effect1_rotateChannel (N : QubitChannel) (V : Gate Qubit) :
    effect1 (rotateChannel N V) = adjointChannel N (star V.val * proj1 * V.val) :=
  adjoint_rotateChannel N V proj1

end
end Paper.BasisTrace
