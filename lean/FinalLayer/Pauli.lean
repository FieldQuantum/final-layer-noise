import FinalLayer.Rotations
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases

/-! Explicit complex Paulis, their tensor products, and unitary
conjugacy. The two copies are ordered by copy, then by qubit. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory Matrix
open scoped Kronecker ComplexConjugate
noncomputable section


abbrev Mat (D : Type) := Matrix D D ℂ
abbrev Gate (D : Type) [Fintype D] [DecidableEq D] := ↥(unitary (Mat D))
abbrev Qubit := Fin 2
abbrev EdgeSpace := Qubit × Qubit
abbrev PLabel := Fin 4
abbrev PairLabel := PLabel × PLabel

def pauli : PLabel → Mat Qubit :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

def pauli2 (p : PairLabel) : Mat EdgeSpace := pauli p.1 ⊗ₖ pauli p.2

variable {D : Type} [Fintype D] [DecidableEq D]

def conjugate (U : Gate D) (P : Mat D) := star U.val * P * U.val

def related (P Q : Mat D) : Prop := ∃ U : Gate D, conjugate U P = Q

theorem compose_gate (U V : Gate D) (P : Mat D) :
    conjugate (U*V) P = conjugate V (conjugate U P) := by
  change star (U.val * V.val) * P * (U.val * V.val) = _
  simp only [conjugate,StarMul.star_mul,mul_assoc]

theorem related_trans {P Q R : Mat D} (h : related P Q) (h' : related Q R) :
    related P R := by
  obtain ⟨U,rfl⟩ := h
  obtain ⟨V,rfl⟩ := h'
  exact ⟨U*V,compose_gate U V P⟩

theorem related_refl (P : Mat D) : related P P := by
  refine ⟨1,?_⟩
  change star (1 : Mat D) * P * 1 = P
  simp

/-- The sum of two anticommuting Hermitian involutions divided by
√2 interchanges them by conjugation. -/
theorem related_anti {P Q : Mat D} (hp : star P = P) (hq : star Q = Q)
    (hp' : P*P=1) (hq' : Q*Q=1) (ha : P*Q = -(Q*P)) : related P Q := by
  let c : ℝ := √(1/2)
  have hc : c*c = 1/2 := Real.mul_self_sqrt (by norm_num)
  let R := c • (P+Q)
  have hr : star R = R := by simp [R,star_smul,hp,hq]
  have hsq : R*R=1 := by
    unfold R
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc,add_mul,mul_add,mul_add,
      hp',hq',ha,add_assoc,← add_assoc (-(Q*P)),neg_add_cancel,zero_add,← two_smul ℝ,
      smul_smul]
    norm_num
  have he : P*R = R*Q := by
    unfold R
    rw [Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,hp',hq',add_comm]
  have hu : R ∈ unitary (Mat D) := unitary.mem_iff.mpr (by rw [hr];exact ⟨hsq,hsq⟩)
  refine ⟨⟨R,hu⟩,?_⟩
  change star R * P * R = Q
  rw [hr,mul_assoc,he,← mul_assoc,hsq,one_mul]

theorem pauli_zero : pauli 0 = 1 := rfl

theorem pauli_star (a : PLabel) : star (pauli a) = pauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_eq_conjTranspose,pauli,Complex.star_def]

theorem pauli_sq (a : PLabel) : pauli a * pauli a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]

set_option maxHeartbeats 1000000 in
theorem pauli_anti (a b : PLabel) (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) :
    pauli a * pauli b = -(pauli b * pauli a) := by
  fin_cases a <;> fin_cases b <;> first | contradiction | skip
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]

theorem pauli2_zero : pauli2 (0,0) = 1 := by
  exact one_kronecker_one

theorem pauli2_star (a : PairLabel) : star (pauli2 a) = pauli2 a := by
  have h (p : PLabel) (i j : Qubit) : star (pauli p j i) = pauli p i j :=
    congrArg (fun A : Mat Qubit => A i j) (pauli_star p)
  ext ⟨i,k⟩ ⟨j,l⟩
  change star (pauli a.1 j i * pauli a.2 l k) = pauli a.1 i j * pauli a.2 k l
  rw [StarMul.star_mul,h,h,mul_comm]

theorem pauli2_sq (a : PairLabel) : pauli2 a * pauli2 a = 1 := by
  unfold pauli2
  rw [← Matrix.mul_kronecker_mul,pauli_sq,pauli_sq,one_kronecker_one]

theorem pauli_orbit (a : PLabel) (h : a ≠ 0) : related (pauli a) (pauli 1) := by
  by_cases he : a = 1
  · rw [he]
    exact related_refl _
  exact related_anti (pauli_star _) (pauli_star _) (pauli_sq _) (pauli_sq _)
    (pauli_anti a 1 h (by decide) he)

theorem across_first (a b c : PLabel) (ha : a ≠ 0) (hc : c ≠ 0) (hn : a ≠ c) :
    related (pauli2 (a,b)) (pauli2 (c,0)) := by
  refine related_anti (pauli2_star _) (pauli2_star _) (pauli2_sq _) (pauli2_sq _) ?_
  simp only [pauli2,← Matrix.mul_kronecker_mul,pauli_zero,one_mul,mul_one,pauli_anti a c ha hc hn]
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [Matrix.kronecker_apply]

theorem across_second (b c : PLabel) (hb : b ≠ 0) (hc : c ≠ 0) (hn : b ≠ c) :
    related (pauli2 (0,b)) (pauli2 (1,c)) := by
  refine related_anti (pauli2_star _) (pauli2_star _) (pauli2_sq _) (pauli2_sq _) ?_
  simp only [pauli2,← Matrix.mul_kronecker_mul,pauli_zero,one_mul,mul_one,pauli_anti b c hb hc hn]
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [Matrix.kronecker_apply]

theorem third_label (a : PLabel) : ∃ c : PLabel, c ≠ 0 ∧ c ≠ 1 ∧ a ≠ c := by
  by_cases h : a = 2
  · exact ⟨3,by decide,by decide,by rw [h]; decide⟩
  exact ⟨2,by decide,by decide,h⟩

theorem pauli2_orbit (p : PairLabel) (h : p ≠ (0,0)) :
    related (pauli2 p) (pauli2 (1,0)) := by
  have h₁ (a b : PLabel) (ha : a ≠ 0) : related (pauli2 (a,b)) (pauli2 (1,0)) := by
    obtain ⟨c,hc,hc',hn⟩ := third_label a
    exact related_trans (across_first a b c ha hc hn) (across_first c 0 1 hc (by decide) hc')
  obtain ⟨a,b⟩ := p
  by_cases ha : a = 0
  · subst a
    obtain ⟨c,hc,_,hn⟩ := third_label b
    exact related_trans (across_second b c (fun hb => h (by rw [hb])) hc hn)
      (h₁ 1 c (by decide))
  exact h₁ a b ha

end
end FinalLayer
