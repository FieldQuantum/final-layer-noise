import Paper.EmpiricalGeneratorLocal
import Paper.SquareFarProduct

/-! # A deterministic obstruction to uniform sampling

Fix the computational outcomes on every site except one. The remaining
two amplitudes form an unnormalized pure qubit. Its three Pauli biases
have Euclidean norm equal to the branch mass. Summing over branches
gives a lower bound on the sum of three TV errors, with no division by
a branch probability and no distributional assumption on the state.
-/
set_option autoImplicit false

namespace Paper.OperationalUniform
open Finset FinalLayer Paper.Circuit Paper.SquareFar
open Paper.Empirical.Binary.Generator (H S)
open Function (update)
noncomputable section

/-- Three unnormalized Pauli biases determine the branch mass. -/
theorem bloch_identity (a b : ℂ) :
    (‖a‖^2 + ‖b‖^2)^2 = (‖a‖^2 - ‖b‖^2)^2 +
      (‖a+b‖^2/2 - ‖a-b‖^2/2)^2 +
      (‖a+Complex.I*b‖^2/2 - ‖a-Complex.I*b‖^2/2)^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.sub_re,
    Complex.add_im,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

private theorem three_abs (m x y z : ℝ) (h : m^2 = x^2 + y^2 + z^2) :
    m ≤ |x| + |y| + |z| := by
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h,sq_abs x,sq_abs y,sq_abs z,
    mul_nonneg (abs_nonneg x) (abs_nonneg y),mul_nonneg (abs_nonneg x) (abs_nonneg z),
    mul_nonneg (abs_nonneg y) (abs_nonneg z)]

theorem branch_lower (a b : ℂ) (u : ℝ) :
    ‖a‖^2 + ‖b‖^2 ≤
      (|‖a‖^2-u| + |‖b‖^2-u|) +
      (|‖a+b‖^2/2-u| + |‖a-b‖^2/2-u|) +
      (|‖a+Complex.I*b‖^2/2-u| + |‖a-Complex.I*b‖^2/2-u|) := by
  have h (x y : ℝ) : |x-y| ≤ |x-u| + |y-u| := by
    rw [abs_sub_comm y u]
    exact abs_sub_le x u y
  exact (three_abs _ _ _ _ (bloch_identity a b)).trans
    (add_le_add (add_le_add (h _ _) (h _ _)) (h _ _))

variable {V : Type} [DecidableEq V]

private theorem H_entries (v : V) (ψ : State V) (x : Config V) :
    ‖applySingle v H ψ (update x v 0)‖^2 = ‖ψ (update x v 0) + ψ (update x v 1)‖^2/2 ∧
    ‖applySingle v H ψ (update x v 1)‖^2 = ‖ψ (update x v 0) - ψ (update x v 1)‖^2/2 := by
  have hH : H.val = Real.sqrt (1/2) • (pauli 1 + pauli 3) := rfl
  have hc (a : ℂ) : ‖(Real.sqrt (1/2):ℂ) * a‖^2 = ‖a‖^2/2 := by
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
    ring
  constructor
  · rw [← hc]
    congr 2
    simp [applySingle,hH,Fin.sum_univ_two,pauli,Complex.real_smul,Function.update_idem,mul_add]
  · rw [← hc]
    congr 2
    simp [applySingle,hH,Fin.sum_univ_two,pauli,Complex.real_smul,Function.update_idem,
      sub_eq_add_neg,mul_add]

private theorem S_entries (v : V) (ψ : State V) (x : Config V) :
    applySingle v S ψ (update x v 0) = ψ (update x v 0) ∧
    applySingle v S ψ (update x v 1) = Complex.I * ψ (update x v 1) := by
  simp [applySingle,S,Fin.sum_univ_two,Function.update_idem]

private def flip (v : V) : Equiv.Perm (Config V) :=
  Function.Involutive.toPerm (fun x => update x v (Equiv.swap (0:Qubit) 1 (x v))) (by
    intro x
    simp [Function.update_idem,Function.update_eq_self])

variable [Fintype V]

/-- Summing the two branches over the entire configuration set counts
each configuration twice. -/
theorem branch_sum (v : V) (f : Config V → ℝ) :
    ∑ x, (f (update x v 0) + f (update x v 1)) = 2 * ∑ x, f x := by
  have h (x : Config V) : f (update x v 0) + f (update x v 1) = f x + f (flip v x) := by
    change _ = f x + f (update x v (Equiv.swap (0:Qubit) 1 (x v)))
    rcases (show ∀ q : Qubit, q = 0 ∨ q = 1 by decide) (x v) with h|h
    · rw [h,Equiv.swap_apply_left,show update x v 0 = x by rw [← h,Function.update_eq_self]]
    · rw [h,Equiv.swap_apply_right,show update x v 1 = x by rw [← h,Function.update_eq_self],add_comm]
  simp_rw [h]
  rw [sum_add_distrib,Equiv.sum_comp,two_mul]

def idealError (ψ : State V) : ℝ := tv (bornProb ψ) (uniform V)

private def pointError (ψ : State V) (x : Config V) : ℝ :=
  |‖ψ x‖^2 - (1/2:ℝ)^Fintype.card V|

private theorem point_sum (ψ : State V) :
    ∑ x, pointError ψ x = 2 * idealError ψ := by
  rw [← Equiv.sum_comp (configBoolEquiv V) (pointError ψ)]
  unfold idealError tv bornProb uniform pointError
  ring

private theorem branch_error (v : V) (ψ : State V) (x : Config V) :
    ‖ψ (update x v 0)‖^2 + ‖ψ (update x v 1)‖^2 ≤
      (pointError ψ (update x v 0) + pointError ψ (update x v 1)) +
      (pointError (applySingle v H ψ) (update x v 0) +
        pointError (applySingle v H ψ) (update x v 1)) +
      (pointError (applySingle v (H*S) ψ) (update x v 0) +
        pointError (applySingle v (H*S) ψ) (update x v 1)) := by
  unfold pointError
  rw [applySingle_mul,(H_entries v ψ x).1,(H_entries v ψ x).2,
    (H_entries v (applySingle v S ψ) x).1,(H_entries v (applySingle v S ψ) x).2,
    (S_entries v ψ x).1,(S_entries v ψ x).2]
  exact branch_lower _ _ _

/-- The sum of TV errors in three output bases is at least one half. -/
theorem three_bases_lower (v : V) (ψ : State V) (hψ : normSqState ψ = 1) :
    1/2 ≤ idealError ψ + idealError (applySingle v H ψ) + idealError (applySingle v (H*S) ψ) := by
  have h := sum_le_sum (s := (univ : Finset (Config V))) fun x _ => branch_error v ψ x
  rw [branch_sum v (fun x => ‖ψ x‖ ^ 2), sum_add_distrib,sum_add_distrib,branch_sum,
    branch_sum,branch_sum,point_sum,point_sum,point_sum] at h
  unfold normSqState at hψ
  linarith

end
end Paper.OperationalUniform
