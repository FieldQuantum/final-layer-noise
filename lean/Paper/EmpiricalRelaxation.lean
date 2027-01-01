import Paper.EmpiricalNoise
import Paper.EmpiricalEnsemble

/-!
# SM S9. The actual Pauli twirl of relaxation and dephasing

The untwirled map transfers the lost excited population to the ground
state. On all complex matrices we prove that Pauli twirling cancels this
translation and leaves exactly the four Kraus probabilities in S9.
-/

set_option autoImplicit false
namespace Paper.Empirical
open Finset FinalLayer Paper.ChannelsConcrete
noncomputable section

def relax (a b : ℝ) (ρ : Mat Qubit) : Mat Qubit :=
  !![ρ 0 0 + (1-(a : ℂ))*ρ 1 1, (b : ℂ)*ρ 0 1;
     (b : ℂ)*ρ 1 0, (a : ℂ)*ρ 1 1]

theorem relax_bloch (a b : ℝ) (u : Fin 3 → ℝ) :
    relax a b (blochDensity u) =
      blochDensity ![b * u 0, b * u 1, a * u 2 + (1-a)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relax,blochDensity,Fin.sum_univ_three,sigma,pauli] <;> ring

def pauliTwirl (N : Mat Qubit → Mat Qubit) (ρ : Mat Qubit) : Mat Qubit :=
  (1/4 : ℂ) • ∑ k : PLabel, pauli k * N (pauli k * ρ * pauli k) * pauli k

variable {a b : ℝ} (hx : 0 ≤ idleX a) (hz : 0 ≤ idleZ a b) (hi : 0 ≤ idleI a b)

theorem relax_shift (ρ : Mat Qubit) :
    relax a b ρ = applyChannel (idleChannel a b hx hz hi) ρ +
      ((1 - (a : ℂ)) * ρ.trace / 2) • pauli 3 := by
  rw [idle_apply]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [relax,pauli,idleI,idleX,idleZ] <;> ring_nf <;> simp [Complex.I_sq]
  ring

theorem pauli_comm (c d : PLabel) (ρ : Mat Qubit) :
    pauli c * (pauli d * ρ * pauli d) * pauli c =
      pauli d * (pauli c * ρ * pauli c) * pauli d := by
  by_cases hc : c = 0
  · simp [hc,pauli_zero]
  by_cases hd : d = 0
  · simp [hd,pauli_zero]
  by_cases h : c = d
  · rw [h]
  rw [← mul_assoc, ← mul_assoc, mul_assoc (_ * _ * ρ), pauli_anti c d hc hd h,
    neg_mul,neg_mul]
  conv_rhs =>
    rw [← mul_assoc, ← mul_assoc, mul_assoc (_ * _ * ρ), pauli_anti c d hc hd h, mul_neg]

theorem idle_covariant (k : PLabel) (ρ : Mat Qubit) :
    applyChannel (idleChannel a b hx hz hi) (pauli k * ρ * pauli k) =
      pauli k * applyChannel (idleChannel a b hx hz hi) ρ * pauli k := by
  simp only [idle_apply,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [pauli_comm 1 k,pauli_comm 2 k,pauli_comm 3 k]

theorem twirl_idle (ρ : Mat Qubit) :
    pauliTwirl (relax a b) ρ = applyChannel (idleChannel a b hx hz hi) ρ := by
  let M := applyChannel (idleChannel a b hx hz hi) ρ
  have h (k : PLabel) :
      pauli k * relax a b (pauli k * ρ * pauli k) * pauli k =
        M + ((1 - (a : ℂ)) * ρ.trace / 2) • (Binary.phase k 3 • pauli 3) := by
    rw [relax_shift hx hz hi,Matrix.trace_mul_cycle,pauli_sq,one_mul,
      idle_covariant, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,Binary.phase_eq]
    unfold M
    rw [← mul_assoc, ← mul_assoc, pauli_sq, one_mul,mul_assoc,pauli_sq,mul_one]
  have hs : ∑ k : PLabel, Binary.phase k 3 = 0 := by
    rw [Binary.phase_sum,if_neg (by decide)]
  rw [pauliTwirl]
  simp only [h,sum_add_distrib,← Finset.smul_sum,← Finset.sum_smul,hs,zero_smul,
    smul_zero,add_zero,sum_const,card_univ,PLabel,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  norm_num [M]

end
end Paper.Empirical
