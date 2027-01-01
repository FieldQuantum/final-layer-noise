import Paper.EmpiricalFrame

/-!
# SM S10. Controlled-NOT as an unsigned Pauli update

Each Pauli has a fixed binary displacement and a character on row indices.
Controlled-NOT acts by a permutation on displacements and by its transpose
on the character. Equality of the squared complex phases determines the
resulting Pauli up to sign.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary.Generator

open FinalLayer
open scoped Kronecker
noncomputable section

def cx (i : EdgeSpace) : EdgeSpace := (i.1,i.2+i.1)

theorem cx_inv : ∀ i, cx (cx i) = i := by decide +kernel

private theorem cx_eq {i j : EdgeSpace} : i = cx j ↔ j = cx i := by
  constructor <;> intro h <;> rw [h,cx_inv]

private theorem cx_add : ∀ i j : EdgeSpace, cx (i+j) = cx i + cx j := by decide +kernel

private def cMat : Mat EdgeSpace := Matrix.of fun i j => if j = cx i then 1 else 0

private theorem cStar : star cMat = cMat := by
  ext i j
  change star (if i = cx j then (1:ℂ) else 0) = if j = cx i then 1 else 0
  simp only [cx_eq (i:=i) (j:=j)]
  split <;> simp

private theorem cLeft (A : Mat EdgeSpace) (i j : EdgeSpace) :
    (cMat * A) i j = A (cx i) j := by
  simp [Matrix.mul_apply,cMat]

private theorem cRight (A : Mat EdgeSpace) (i j : EdgeSpace) :
    (A * cMat) i j = A i (cx j) := by
  have h (k : EdgeSpace) : cMat k j = if k = cx j then 1 else 0 := by
    unfold cMat
    simp only [Matrix.of_apply]
    simp only [cx_eq (i:=j) (j:=k)]
  simp [Matrix.mul_apply,h]

private theorem cSquare : cMat * cMat = 1 := by
  ext i j
  rw [cLeft]
  simp only [cMat,Matrix.of_apply,cx_inv,Matrix.one_apply,eq_comm]

def CX : Gate EdgeSpace :=
  ⟨cMat, unitary.mem_iff.mpr (by rw [cStar]; exact ⟨cSquare,cSquare⟩)⟩

theorem conjugate_CX (A : Mat EdgeSpace) (i j : EdgeSpace) :
    conjugate CX A i j = A (cx i) (cx j) := by
  simp only [CX,conjugate,cStar,cRight,cLeft]

def x (a : PLabel) : Qubit := if a = 0 ∨ a = 3 then 0 else 1
def z (a : PLabel) : Qubit := if a = 0 ∨ a = 1 then 0 else 1

def label (u v : Qubit) : PLabel :=
  if u = 0 then (if v = 0 then 0 else 3) else (if v = 0 then 1 else 2)

/-- The control is the first wire. -/
def cLabel (a : PairLabel) : PairLabel :=
  (label (x a.1) (z a.1 + z a.2), label (x a.2 + x a.1) (z a.2))

private def sgn (t : Qubit) : ℂ := if t = 0 then 1 else -1
private def unitPhase (a : PLabel) : ℂ := if a = 2 then -Complex.I else 1
private def pairUnit (a : PairLabel) : ℂ := unitPhase a.1 * unitPhase a.2
private def shift (a : PairLabel) : EdgeSpace := (x a.1,x a.2)
private def parity (a : PairLabel) (i : EdgeSpace) : Qubit :=
  i.1 * z a.1 + i.2 * z a.2

private theorem sgn_add (u v : Qubit) : sgn (u+v) = sgn u * sgn v := by
  fin_cases u <;> fin_cases v <;> simp +decide [sgn]

private theorem unitPhase_sq (a : PLabel) : unitPhase a ^ 2 = sgn (x a * z a) := by
  fin_cases a <;> simp +decide [unitPhase,sgn,x,z, pow_two,Complex.I_mul_I]

private theorem pairUnit_sq (a : PairLabel) : pairUnit a ^ 2 = sgn (parity a (shift a)) := by
  simp only [pairUnit,mul_pow,unitPhase_sq,shift,parity,sgn_add]

private theorem pauli_entry (a : PLabel) (i j : Qubit) :
    pauli a i j = if j = i+x a then unitPhase a * sgn (i*z a) else 0 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp +decide [pauli, Matrix.one_apply, x,z,unitPhase,sgn]

private theorem pauli2_entry (a : PairLabel) (i j : EdgeSpace) :
    pauli2 a i j = if j = i + shift a then pairUnit a * sgn (parity a i) else 0 := by
  simp only [pauli2, Matrix.kroneckerMap_apply, pauli_entry, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, parity, pairUnit, shift, sgn_add]
  split_ifs <;> simp_all
  ring

private theorem shift_cLabel : ∀ a, shift (cLabel a) = cx (shift a) := by decide +kernel
private theorem parity_cLabel : ∀ a i, parity (cLabel a) i = parity a (cx i) := by decide +kernel

private theorem pairUnit_cLabel (a : PairLabel) :
    pairUnit a = pairUnit (cLabel a) ∨ pairUnit a = -pairUnit (cLabel a) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [pairUnit_sq, pairUnit_sq, shift_cLabel, parity_cLabel, cx_inv]

theorem transport_CX (a : PairLabel) : Transports CX a (cLabel a) := by
  have he (i j : EdgeSpace) : cx j = cx i + shift a ↔ j = i + shift (cLabel a) := by
    rw [shift_cLabel,eq_comm,cx_eq,cx_add,cx_inv]
  rcases pairUnit_cLabel a with h | h
  · left
    ext i j
    simp only [conjugate_CX, pauli2_entry, he, parity_cLabel, h]
  right
  ext i j
  simp only [conjugate_CX, Matrix.neg_apply, pauli2_entry, he, parity_cLabel, h]
  split <;> simp

end
end Paper.Empirical.Binary.Generator
