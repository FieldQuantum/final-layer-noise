import Paper.EmpiricalClifford

/-!
# SM S10. Unsigned two-qubit Clifford action

The Pauli conjugation signs may be discarded when computing commutation
relations. We derive preservation of the binary symplectic form directly
from the unitary matrices and obtain inverse permutations of Pauli labels.
-/

set_option autoImplicit false

namespace Paper.Empirical.Binary

open Finset FinalLayer
open scoped Kronecker
noncomputable section

def phase (a b : PLabel) : ℝ :=
  if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then -1 else 1

def pairPhase (a b : PairLabel) : ℝ := phase a.1 b.1 * phase a.2 b.2

theorem phase_eq (a b : PLabel) :
    pauli a * pauli b * pauli a = phase a b • pauli b := by
  by_cases ha : a = 0
  · simp [ha, phase, pauli_zero]
  by_cases hb : b = 0
  · simp [hb, phase, pauli_zero, pauli_sq]
  by_cases he : a = b
  · simp [he, phase, pauli_sq]
  rw [pauli_anti a b ha hb he, neg_mul, mul_assoc, pauli_sq, mul_one]
  simp [phase, ha, hb, he]

theorem pairPhase_eq (a b : PairLabel) :
    pauli2 a * pauli2 b * pauli2 a = pairPhase a b • pauli2 b := by
  unfold pauli2 pairPhase
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, phase_eq, phase_eq,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

theorem phase_ext (a b : PLabel) (h : phase a 1 = phase b 1)
    (g : phase a 3 = phase b 3) : a = b := by
  fin_cases a <;> fin_cases b <;> simp +decide [phase] at * <;> norm_num at *

theorem pairPhase_ext {a b : PairLabel} (h : ∀ c, pairPhase a c = pairPhase b c) :
    a = b := by
  apply Prod.ext
  · apply phase_ext
    · simpa [pairPhase, show ∀ a, phase a 0 = 1 by simp [phase]] using h (1,0)
    · simpa [pairPhase, show ∀ a, phase a 0 = 1 by simp [phase]] using h (3,0)
  · apply phase_ext
    · simpa [pairPhase, show ∀ a, phase a 0 = 1 by simp [phase]] using h (0,1)
    · simpa [pairPhase, show ∀ a, phase a 0 = 1 by simp [phase]] using h (0,3)

private theorem conj_mul (U : Gate EdgeSpace) (P Q : Mat EdgeSpace) :
    conjugate U (P * Q) = conjugate U P * conjugate U Q := by
  unfold conjugate
  rw [mul_assoc (star _) (P * Q), mul_assoc (star _ * P) U.val,
    ← mul_assoc U.val, ← mul_assoc U.val, (unitary.mem_iff.mp U.prop).2, one_mul,
    mul_assoc, mul_assoc]

private theorem phase_unique {x y : ℝ} (a : PairLabel)
    (h : x • pauli2 a = y • pauli2 a) : x = y := by
  have hh := congrArg (fun M : Mat EdgeSpace => M * pauli2 a) h
  simp only [Matrix.smul_mul, pauli2_sq] at hh
  have he := congrArg (fun M : Mat EdgeSpace => M (0,0) (0,0)) hh
  simpa using he

def Transports (U : Gate EdgeSpace) (a b : PairLabel) : Prop :=
  conjugate U (pauli2 a) = pauli2 b ∨ conjugate U (pauli2 a) = -pauli2 b

/-- All independent choices of the conjugation signs give the same form. -/
theorem symplectic {U : Gate EdgeSpace} {a b c d : PairLabel}
    (h : Transports U a b) (g : Transports U c d) :
    pairPhase a c = pairPhase b d := by
  have e := congrArg (conjugate U) (pairPhase_eq a c)
  rw [conj_mul, conj_mul, show conjugate U (pairPhase a c • pauli2 c) =
    pairPhase a c • conjugate U (pauli2 c) by simp [conjugate, Matrix.mul_smul,
      Matrix.smul_mul]] at e
  apply phase_unique d
  rcases h with h | h <;> rcases g with g | g <;>
    simpa [h, g, pairPhase_eq] using e.symm

open Classical in
def backward (U : Gate EdgeSpace) (a : PairLabel) : PairLabel :=
  if hu : CliffordGate U then (hu a).choose else a

theorem backward_spec {U : Gate EdgeSpace} (hu : CliffordGate U) (a : PairLabel) :
    Transports U a (backward U a) := by
  rw [backward, dif_pos hu]
  exact (hu a).choose_spec

theorem backward_phase {U : Gate EdgeSpace} (hu : CliffordGate U) (a b : PairLabel) :
    pairPhase a b = pairPhase (backward U a) (backward U b) :=
  symplectic (backward_spec hu a) (backward_spec hu b)

theorem backward_injective {U : Gate EdgeSpace} (hu : CliffordGate U) :
    Function.Injective (backward U) := by
  intro a b h
  apply pairPhase_ext
  intro c
  rw [backward_phase hu a c, backward_phase hu b c, h]

def forward (U : Gate EdgeSpace) : PairLabel → PairLabel := Function.invFun (backward U)

theorem backward_forward {U : Gate EdgeSpace} (hu : CliffordGate U) (a : PairLabel) :
    backward U (forward U a) = a :=
  Function.rightInverse_invFun (Finite.surjective_of_injective (backward_injective hu)) a

theorem forward_spec {U : Gate EdgeSpace} (hu : CliffordGate U) (a : PairLabel) :
    Transports U (forward U a) a := by
  have h := backward_spec hu (forward U a)
  rwa [backward_forward hu] at h

theorem forward_eq {U : Gate EdgeSpace} (hu : CliffordGate U) {a b : PairLabel}
    (h : Transports U b a) : forward U a = b := by
  apply pairPhase_ext
  intro c
  rw [symplectic (forward_spec hu a) (backward_spec hu c),
    symplectic h (backward_spec hu c)]

end
end Paper.Empirical.Binary
