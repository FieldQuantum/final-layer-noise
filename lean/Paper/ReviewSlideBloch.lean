import Paper.ReviewSlideCovariance
import Paper.SphereAxis

/-!
# The second moment of the uniformly rotated Bloch direction
-/

set_option autoImplicit false
namespace Paper.ReviewSlide.Pauli
open Finset MeasureTheory FinalLayer Matrix Paper.AllToAll Paper.HaarMeasure
open scoped Kronecker Classical
noncomputable section

open Paper.SphereAxis Paper.ChannelsConcrete

theorem bloch_coeff (i : Fin 3) (W : Gate Qubit) :
    dirU2 W i = coefficient 2 (pauli i.succ) (conjugate W (pauli 3)) := by
  change 1/2 * (pauli i.succ * conjugate W (pauli 3)).trace.re = _
  rw [coefficient]
  push_cast
  ring

theorem bloch_covariance (i j : Fin 3) :
    (∫ W, dirU2 W i * dirU2 W j ∂haarU2) = if i = j then 1/3 else 0 := by
  have he := frame_average (by decide : 0 < 2) pauli single_frame pauli_star
    (by simpa using orthogonal) 0 1 pauli_zero pauli_orbit
    (show (3:PLabel) ≠ 0 by decide) i.succ j.succ
  rw [show ((Fintype.card PLabel - 1 : ℕ) : ℝ) = 3 by norm_num [PLabel]] at he
  simp_rw [← bloch_coeff] at he
  have h : i.succ ≠ 0 := Fin.succ_ne_zero i
  simp only [Fin.succ_inj,h,ne_eq,not_false_eq_true,and_true] at he
  split_ifs at he ⊢ <;> linarith

theorem bloch_twirl (F : MatrixTest Qubit) (hc : ∀ a, Continuous (probe F (pauli a))) :
    (∫ W, F ((∑ i, (dirU2 W i : ℂ) • sigma i) ⊗ₖ
      (∑ i, (dirU2 W i : ℂ) • sigma i)) ∂haarU2) =
        (2 * F (copySwap Qubit) - F 1)/3 := by
  have h := concrete_haar_qubit F hc 3 (by decide)
  simpa only [probe,copies_tensor,← conj_Z_eq_dirU2,conjugate] using h

end
end Paper.ReviewSlide.Pauli
