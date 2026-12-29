import FinalLayer.Channels
import FinalLayer.Pauli
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Single-qubit CPTP channels, spectral reduction of binary readout effects,
Bloch representation and effective-rate bounds, canonical noise examples,
2×2 Weyl eigenvalue clipping, and the n-qubit POVM perturbation hybrid bound. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real Matrix
open scoped ComplexConjugate
noncomputable section

/-! ### 1. Bit/qubit conversion and 2×2 Hermitian Pauli decomposition -/

def bitToQubit (b : Bool) : Qubit := if b then 1 else 0

def qubitToBit (q : Qubit) : Bool := q == 1

theorem qubitToBit_bitToQubit (b : Bool) : qubitToBit (bitToQubit b) = b := by
  cases b <;> rfl

theorem bitToQubit_qubitToBit (q : Qubit) : bitToQubit (qubitToBit q) = q := by
  fin_cases q <;> rfl

def bitQubitEquiv : Bool ≃ Qubit where
  toFun := bitToQubit
  invFun := qubitToBit
  left_inv := qubitToBit_bitToQubit
  right_inv := bitToQubit_qubitToBit

def projBit (b : Bool) : Mat Qubit :=
  if b then !![0, 0; 0, 1] else !![1, 0; 0, 0]

theorem projBit_add : projBit false + projBit true = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [projBit]

theorem projBit_star (b : Bool) : star (projBit b) = projBit b := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [projBit, Matrix.star_eq_conjTranspose]

/-- Real trace-part `s = Re(tr M)` and Bloch vector `a = (Re tr(M σ_x), Re tr(M σ_y), Re tr(M σ_z))`
of a 2×2 matrix `M`. For Hermitian `M`, `M = (1/2) (s I + a · σ)`. -/
def hermTrace (M : Mat Qubit) : ℝ := (M.trace).re

def hermBloch (M : Mat Qubit) : Fin 3 → ℝ :=
  ![2 * (M 0 1).re, -2 * (M 0 1).im, (M 0 0 - M 1 1).re]

def pauliCombo (s : ℝ) (a : Fin 3 → ℝ) : Mat Qubit :=
  ((1 / 2 : ℝ) : ℂ) •
    ((s : ℂ) • pauli 0 + (a 0 : ℂ) • pauli 1 + (a 1 : ℂ) • pauli 2 + (a 2 : ℂ) • pauli 3)

theorem hermTrace_pauliCombo (s : ℝ) (a : Fin 3 → ℝ) :
    hermTrace (pauliCombo s a) = s := by
  simp [hermTrace, pauliCombo, pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

theorem hermBloch_pauliCombo (s : ℝ) (a : Fin 3 → ℝ) :
    hermBloch (pauliCombo s a) = a := by
  ext k
  fin_cases k <;> (simp [hermBloch, pauliCombo, pauli]; try ring)

theorem hermitian_eq_pauliCombo {M : Mat Qubit} (hM : M.IsHermitian) :
    M = pauliCombo (hermTrace M) (hermBloch M) := by
  have h00 : (M 0 0).im = 0 := by
    have h := congrArg (fun A : Mat Qubit => (A 0 0).im) hM
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h11 : (M 1 1).im = 0 := by
    have h := congrArg (fun A : Mat Qubit => (A 1 1).im) hM
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h10 : M 1 0 = conj (M 0 1) := by
    have h := congrArg (fun A : Mat Qubit => A 1 0) hM
    simpa [Matrix.conjTranspose_apply] using h.symm
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliCombo, hermTrace, hermBloch, pauli, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two, h00, h11, h10] <;>
    ring

theorem hermBloch_eq_trace {M : Mat Qubit} (hM : M.IsHermitian) (k : Fin 3) :
    hermBloch M k = (M * pauli k.succ).trace.re := by
  have h10 : M 1 0 = conj (M 0 1) := by
    have h := congrArg (fun A : Mat Qubit => A 1 0) hM
    simpa [Matrix.conjTranspose_apply] using h.symm
  fin_cases k <;>
    simp [hermBloch, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, h10] <;>
    ring

def vecNormSq3 (a : Fin 3 → ℝ) : ℝ := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2

def vecNorm3 (a : Fin 3 → ℝ) : ℝ := Real.sqrt (vecNormSq3 a)

theorem vecNormSq3_nonneg (a : Fin 3 → ℝ) : 0 ≤ vecNormSq3 a := by
  unfold vecNormSq3; positivity

theorem vecNorm3_nonneg (a : Fin 3 → ℝ) : 0 ≤ vecNorm3 a :=
  Real.sqrt_nonneg _

theorem vecNorm3_sq (a : Fin 3 → ℝ) : vecNorm3 a ^ 2 = vecNormSq3 a :=
  Real.sq_sqrt (vecNormSq3_nonneg a)

theorem vecNorm3_triangle (a b : Fin 3 → ℝ) :
    vecNorm3 (a + b) ≤ vecNorm3 a + vecNorm3 b := by
  have hcs : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 ≤ vecNorm3 a * vecNorm3 b := by
    have hsq : (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 ≤
        vecNormSq3 a * vecNormSq3 b := by
      unfold vecNormSq3
      nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0),
        sq_nonneg (a 0 * b 2 - a 2 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1)]
    have hmul : (vecNorm3 a * vecNorm3 b) ^ 2 = vecNormSq3 a * vecNormSq3 b := by
      rw [mul_pow, vecNorm3_sq, vecNorm3_sq]
    nlinarith [mul_nonneg (vecNorm3_nonneg a) (vecNorm3_nonneg b)]
  have h1 : vecNorm3 (a + b) ^ 2 ≤ (vecNorm3 a + vecNorm3 b) ^ 2 := by
    rw [vecNorm3_sq]
    have h2 : vecNormSq3 (a + b) =
        vecNormSq3 a + vecNormSq3 b + 2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) := by
      simp [vecNormSq3]; ring
    rw [h2, add_sq, vecNorm3_sq, vecNorm3_sq]
    linarith
  nlinarith [vecNorm3_nonneg (a + b), vecNorm3_nonneg a, vecNorm3_nonneg b]

theorem vecNorm3_neg (a : Fin 3 → ℝ) : vecNorm3 (-a) = vecNorm3 a := by
  simp [vecNorm3, vecNormSq3]

theorem abs_vecNorm3_sub (a b : Fin 3 → ℝ) :
    |vecNorm3 a - vecNorm3 b| ≤ vecNorm3 (a - b) := by
  rw [abs_le]
  have h1 := vecNorm3_triangle (a - b) b
  have h2 := vecNorm3_triangle (b - a) a
  rw [sub_add_cancel] at h1 h2
  have h3 : vecNorm3 (b - a) = vecNorm3 (a - b) := by
    rw [show b - a = -(a - b) by abel, vecNorm3_neg]
  constructor <;> linarith

/-! ### 2. Explicit 2×2 Hermitian spectral decomposition -/

def hermEigHi (M : Mat Qubit) : ℝ := (hermTrace M + vecNorm3 (hermBloch M)) / 2

def hermEigLo (M : Mat Qubit) : ℝ := (hermTrace M - vecNorm3 (hermBloch M)) / 2

theorem hermEigLo_le_hi (M : Mat Qubit) : hermEigLo M ≤ hermEigHi M := by
  unfold hermEigLo hermEigHi
  linarith [vecNorm3_nonneg (hermBloch M)]

theorem hermEig_diff (M : Mat Qubit) :
    hermEigHi M - hermEigLo M = vecNorm3 (hermBloch M) := by
  unfold hermEigHi hermEigLo; ring

theorem hermEig_sum (M : Mat Qubit) :
    hermEigHi M + hermEigLo M = hermTrace M := by
  unfold hermEigHi hermEigLo; ring

/-- Construct an explicit SU(2) unitary `U` satisfying `U * σ_z * U† = u · σ`
for any unit vector `u ∈ S^2`. -/
def su2FromUnit (u : Fin 3 → ℝ) (hu : vecNormSq3 u = 1) : Gate Qubit :=
  let α : ℂ :=
    if 0 ≤ u 2 then (Real.sqrt ((1 + u 2) / 2) : ℂ)
    else ⟨u 0 / (2 * Real.sqrt ((1 - u 2) / 2)), -u 1 / (2 * Real.sqrt ((1 - u 2) / 2))⟩
  let β : ℂ :=
    if 0 ≤ u 2 then ⟨u 0 / (2 * Real.sqrt ((1 + u 2) / 2)), u 1 / (2 * Real.sqrt ((1 + u 2) / 2))⟩
    else (Real.sqrt ((1 - u 2) / 2) : ℂ)
  let U : Mat Qubit := !![α, -conj β; β, conj α]
  ⟨U, by
    have hnorm : Complex.normSq α + Complex.normSq β = 1 := by
      have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 - u 2 ^ 2 := by
        unfold vecNormSq3 at hu; linarith
      by_cases hz : 0 ≤ u 2
      · have hpos : 0 < (1 + u 2) / 2 := by linarith
        set r := Real.sqrt ((1 + u 2) / 2)
        have hsq : r ^ 2 = (1 + u 2) / 2 := Real.sq_sqrt hpos.le
        have hne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hα : Complex.normSq α = r * r := by simp only [α, if_pos hz, Complex.normSq_ofReal]; rfl
        have hβ : Complex.normSq β = (u 0 / (2 * r)) * (u 0 / (2 * r)) +
            (u 1 / (2 * r)) * (u 1 / (2 * r)) := by simp only [β, if_pos hz, Complex.normSq_mk]; rfl
        rw [hα, hβ]
        field_simp [hne]
        nlinarith [hsq, hu']
      · push_neg at hz
        have hpos : 0 < (1 - u 2) / 2 := by linarith
        set r := Real.sqrt ((1 - u 2) / 2)
        have hsq : r ^ 2 = (1 - u 2) / 2 := Real.sq_sqrt hpos.le
        have hne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hα : Complex.normSq α = (u 0 / (2 * r)) * (u 0 / (2 * r)) +
            (-u 1 / (2 * r)) * (-u 1 / (2 * r)) := by
          simp only [α, if_neg (not_le.mpr hz), Complex.normSq_mk]; rfl
        have hβ : Complex.normSq β = r * r := by
          simp only [β, if_neg (not_le.mpr hz), Complex.normSq_ofReal]; rfl
        rw [hα, hβ]
        field_simp [hne]
        nlinarith [hsq, hu']
    have hnormC' : α * conj α + β * conj β = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hnorm, Complex.ofReal_one]
    rw [unitary.mem_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply]
      · linear_combination hnormC'
      · ring
      · ring
      · linear_combination hnormC'
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply]
      · linear_combination hnormC'
      · ring
      · ring
      · linear_combination hnormC'⟩

theorem su2FromUnit_pauliZ (u : Fin 3 → ℝ) (hu : vecNormSq3 u = 1) :
    (su2FromUnit u hu).val * pauli 3 * star (su2FromUnit u hu).val =
      (u 0 : ℂ) • pauli 1 + (u 1 : ℂ) • pauli 2 + (u 2 : ℂ) • pauli 3 := by
  let α : ℂ :=
    if 0 ≤ u 2 then (Real.sqrt ((1 + u 2) / 2) : ℂ)
    else ⟨u 0 / (2 * Real.sqrt ((1 - u 2) / 2)), -u 1 / (2 * Real.sqrt ((1 - u 2) / 2))⟩
  let β : ℂ :=
    if 0 ≤ u 2 then ⟨u 0 / (2 * Real.sqrt ((1 + u 2) / 2)), u 1 / (2 * Real.sqrt ((1 + u 2) / 2))⟩
    else (Real.sqrt ((1 - u 2) / 2) : ℂ)
  have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 - u 2 ^ 2 := by
    unfold vecNormSq3 at hu; linarith
  have hdiff : Complex.normSq α - Complex.normSq β = u 2 := by
    by_cases hz : 0 ≤ u 2
    · have hpos : 0 < (1 + u 2) / 2 := by linarith
      set r := Real.sqrt ((1 + u 2) / 2)
      have hsq : r ^ 2 = (1 + u 2) / 2 := Real.sq_sqrt hpos.le
      have hne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hα : Complex.normSq α = r * r := by simp only [α, if_pos hz, Complex.normSq_ofReal]; rfl
      have hβ : Complex.normSq β = (u 0 / (2 * r)) * (u 0 / (2 * r)) +
          (u 1 / (2 * r)) * (u 1 / (2 * r)) := by simp only [β, if_pos hz, Complex.normSq_mk]; rfl
      rw [hα, hβ]
      field_simp [hne]; nlinarith [hsq, hu']
    · push_neg at hz
      have hpos : 0 < (1 - u 2) / 2 := by linarith
      set r := Real.sqrt ((1 - u 2) / 2)
      have hsq : r ^ 2 = (1 - u 2) / 2 := Real.sq_sqrt hpos.le
      have hne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hα : Complex.normSq α = (u 0 / (2 * r)) * (u 0 / (2 * r)) +
          (-u 1 / (2 * r)) * (-u 1 / (2 * r)) := by
        simp only [α, if_neg (not_le.mpr hz), Complex.normSq_mk]; rfl
      have hβ : Complex.normSq β = r * r := by
        simp only [β, if_neg (not_le.mpr hz), Complex.normSq_ofReal]; rfl
      rw [hα, hβ]
      field_simp [hne]; nlinarith [hsq, hu']
  have hcross : 2 * (α * conj β) = ⟨u 0, -u 1⟩ := by
    by_cases hz : 0 ≤ u 2
    · have hpos : 0 < (1 + u 2) / 2 := by linarith
      set r := Real.sqrt ((1 + u 2) / 2)
      have hne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hα : α = (r : ℂ) := by simp only [α, if_pos hz]; rfl
      have hβ : β = ⟨u 0 / (2 * r), u 1 / (2 * r)⟩ := by simp only [β, if_pos hz]; rfl
      rw [hα, hβ]
      apply Complex.ext <;> (simp [Complex.conj_re, Complex.conj_im]; field_simp [hne]; ring)
    · push_neg at hz
      have hpos : 0 < (1 - u 2) / 2 := by linarith
      set r := Real.sqrt ((1 - u 2) / 2)
      have hne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hα : α = ⟨u 0 / (2 * r), -u 1 / (2 * r)⟩ := by simp only [α, if_neg (not_le.mpr hz)]; rfl
      have hβ : β = (r : ℂ) := by simp only [β, if_neg (not_le.mpr hz)]; rfl
      rw [hα, hβ]
      apply Complex.ext <;> (simp [Complex.conj_re, Complex.conj_im]; field_simp [hne]; ring)
  have hcross' : 2 * (β * conj α) = ⟨u 0, u 1⟩ := by
    have h := congrArg conj hcross
    have h1 : conj (2 * (α * conj β)) = 2 * (β * conj α) := by
      rw [map_mul, map_mul, map_ofNat, starRingEnd_self_apply]; ring
    rw [h1] at h
    rw [h]
    apply Complex.ext <;> simp
  have hdiffC : α * conj α - β * conj β = (u 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_sub, hdiff]
  have hU : (su2FromUnit u hu).val = !![α, -conj β; β, conj α] := rfl
  have hp1 : pauli 1 = !![0, 1; 1, 0] := rfl
  have hp2 : pauli 2 = !![0, -Complex.I; Complex.I, 0] := rfl
  have hp3 : pauli 3 = !![1, 0; 0, -1] := rfl
  rw [hU, hp1, hp2, hp3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.of_apply, smul_eq_mul, Fin.isValue, RCLike.star_def,
      map_neg, starRingEnd_self_apply, Fin.zero_eta, Fin.mk_one]
  · calc (α * 1 + -conj β * 0) * conj α + (α * 0 + -conj β * -1) * -β
        = α * conj α - β * conj β := by ring
      _ = (u 2 : ℂ) := hdiffC
      _ = (u 0 : ℂ) * 0 + (u 1 : ℂ) * 0 + (u 2 : ℂ) * 1 := by ring
  · calc (α * 1 + -conj β * 0) * conj β + (α * 0 + -conj β * -1) * α
        = 2 * (α * conj β) := by ring
      _ = ⟨u 0, -u 1⟩ := hcross
      _ = (u 0 : ℂ) * 1 + (u 1 : ℂ) * -Complex.I + (u 2 : ℂ) * 0 := by apply Complex.ext <;> simp
  · calc (β * 1 + conj α * 0) * conj α + (β * 0 + conj α * -1) * -β
        = 2 * (β * conj α) := by ring
      _ = ⟨u 0, u 1⟩ := hcross'
      _ = (u 0 : ℂ) * 1 + (u 1 : ℂ) * Complex.I + (u 2 : ℂ) * 0 := by apply Complex.ext <;> simp
  · calc (β * 1 + conj α * 0) * conj β + (β * 0 + conj α * -1) * α
        = -(α * conj α - β * conj β) := by ring
      _ = -(u 2 : ℂ) := by rw [hdiffC]
      _ = (u 0 : ℂ) * 0 + (u 1 : ℂ) * 0 + (u 2 : ℂ) * -1 := by ring

/-- Diagonalizing unitary `V` for any 2×2 Hermitian matrix `M`, satisfying
`V * M * V† = diag(λ₊, λ₋)`. -/
def hermDiagGate (M : Mat Qubit) : Gate Qubit :=
  let a := hermBloch M
  let r := vecNorm3 a
  if hr : r = 0 then 1
  else
    have hu : vecNormSq3 (fun k => a k / r) = 1 := by
      unfold vecNormSq3
      have hr2 : r ^ 2 = vecNormSq3 a := vecNorm3_sq a
      have hrne : r ≠ 0 := hr
      field_simp [hrne]
      unfold vecNormSq3 at hr2; linarith
    (su2FromUnit (fun k => a k / r) hu)⁻¹

def diag2 (d0 d1 : ℝ) : Mat Qubit := !![(d0 : ℂ), 0; 0, (d1 : ℂ)]

theorem hermDiagGate_diag {M : Mat Qubit} (hM : M.IsHermitian) :
    (hermDiagGate M).val * M * star (hermDiagGate M).val =
      diag2 (hermEigHi M) (hermEigLo M) := by
  have hM' := hermitian_eq_pauliCombo hM
  let a := hermBloch M
  let r := vecNorm3 a
  have hpauli_diag :
      (hermDiagGate M).val *
        ((a 0 : ℂ) • pauli 1 + (a 1 : ℂ) • pauli 2 + (a 2 : ℂ) • pauli 3) *
        star (hermDiagGate M).val = (r : ℂ) • pauli 3 := by
    unfold hermDiagGate
    dsimp only
    by_cases hr : r = 0
    · rw [dif_pos hr]
      have hsq : vecNormSq3 a = 0 := by
        have h := vecNorm3_sq a
        change r ^ 2 = vecNormSq3 a at h
        rw [hr] at h; linarith
      have ha0 : a 0 = 0 := by unfold vecNormSq3 at hsq; nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]
      have ha1 : a 1 = 0 := by unfold vecNormSq3 at hsq; nlinarith [sq_nonneg (a 0), sq_nonneg (a 2)]
      have ha2 : a 2 = 0 := by unfold vecNormSq3 at hsq; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      simp [hr, ha0, ha1, ha2]
    · rw [dif_neg hr]
      have hu : vecNormSq3 (fun k => a k / r) = 1 := by
        unfold vecNormSq3
        have hr2 : r ^ 2 = vecNormSq3 a := vecNorm3_sq a
        field_simp [hr]; unfold vecNormSq3 at hr2; linarith
      let U := su2FromUnit (fun k => a k / r) hu
      have hU := su2FromUnit_pauliZ (fun k => a k / r) hu
      have hU' : (a 0 : ℂ) • pauli 1 + (a 1 : ℂ) • pauli 2 + (a 2 : ℂ) • pauli 3 =
          (r : ℂ) • (U.val * pauli 3 * star U.val) := by
        rw [hU, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
        have hdiv : ∀ x : ℝ, (r : ℂ) * ((x / r : ℝ) : ℂ) = (x : ℂ) := fun x => by
          rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hr]
        simp only [hdiv]
      change star U.val * ((a 0 : ℂ) • pauli 1 + (a 1 : ℂ) • pauli 2 + (a 2 : ℂ) • pauli 3) *
        star (star U.val) = (r : ℂ) • pauli 3
      rw [star_star, hU', Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, U.2.1, Matrix.one_mul, Matrix.mul_assoc, U.2.1, Matrix.mul_one]
  conv_lhs => arg 1; arg 2; rw [hM']
  let hV := hermDiagGate M
  have hVV : hV.val * star hV.val = 1 := hV.2.2
  have h1 : hV.val * pauliCombo (hermTrace M) a * star hV.val =
      ((1 / 2 : ℝ) : ℂ) • ((hermTrace M : ℂ) • pauli 0 + (r : ℂ) • pauli 3) := by
    unfold pauliCombo
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [show (hermTrace M : ℂ) • pauli 0 + (a 0 : ℂ) • pauli 1 + (a 1 : ℂ) • pauli 2 +
        (a 2 : ℂ) • pauli 3 =
      (hermTrace M : ℂ) • pauli 0 +
        ((a 0 : ℂ) • pauli 1 + (a 1 : ℂ) • pauli 2 + (a 2 : ℂ) • pauli 3) by abel]
    rw [Matrix.mul_add, Matrix.add_mul, hpauli_diag]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, pauli_zero, Matrix.mul_one, hVV]
  change hV.val * pauliCombo (hermTrace M) a * star hV.val = _
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [diag2, hermEigHi, hermEigLo, pauli, r, a]; try ring)

theorem hermDiagGate_reconstruct {M : Mat Qubit} (hM : M.IsHermitian) :
    M = star (hermDiagGate M).val * diag2 (hermEigHi M) (hermEigLo M) * (hermDiagGate M).val := by
  let V := hermDiagGate M
  have hd : V.val * M * star V.val = diag2 (hermEigHi M) (hermEigLo M) :=
    hermDiagGate_diag hM
  calc M = (star V.val * V.val) * M * (star V.val * V.val) := by
        rw [V.2.1, Matrix.one_mul, Matrix.mul_one]
    _ = star V.val * (V.val * M * star V.val) * V.val := by
        simp only [Matrix.mul_assoc]
    _ = star V.val * diag2 (hermEigHi M) (hermEigLo M) * V.val := by rw [hd]

/-! ### 3. Quadratic forms, PSD characterization, and operator norm -/

def quadForm (M : Mat Qubit) (v : Qubit → ℂ) : ℂ :=
  dotProduct (star v) (M *ᵥ v)

def vecNormSq2 (v : Qubit → ℂ) : ℝ := ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2

private theorem hermitian_conj (A M : Mat Qubit) (hM : M.IsHermitian) :
    (star A * M * A).IsHermitian := by
  change (star A * M * A)ᴴ = star A * M * A
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_assoc]

private theorem quadForm_conj (A M : Mat Qubit) (v : Qubit → ℂ) :
    quadForm (star A * M * A) v = quadForm M (A *ᵥ v) := by
  unfold quadForm
  calc dotProduct (star v) ((star A * M * A) *ᵥ v)
      = dotProduct (star v) (star A *ᵥ (M *ᵥ (A *ᵥ v))) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = dotProduct (star v ᵥ* star A) (M *ᵥ (A *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (star (A *ᵥ v)) (M *ᵥ (A *ᵥ v)) := by
          rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose]

theorem quadForm_diag2 (d0 d1 : ℝ) (v : Qubit → ℂ) :
    quadForm (diag2 d0 d1) v =
      ((d0 * ‖v 0‖ ^ 2 + d1 * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
  simp only [quadForm, diag2, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.of_apply, mul_zero, add_zero, zero_mul, zero_add]
  have h0 : conj (v 0) * ((d0 : ℂ) * v 0) = ((d0 * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mul_assoc, mul_comm (conj (v 0)), mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have h1 : conj (v 1) * ((d1 : ℂ) * v 1) = ((d1 * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mul_assoc, mul_comm (conj (v 1)), mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [h0, h1, Complex.ofReal_add]

theorem vecNormSq2_unitary (V : Gate Qubit) (v : Qubit → ℂ) :
    vecNormSq2 (V.val *ᵥ v) = vecNormSq2 v := by
  have h : dotProduct (star (V.val *ᵥ v)) (V.val *ᵥ v) = dotProduct (star v) v := by
    rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, V.2.1, Matrix.vecMul_one]
  have hre := congrArg Complex.re h
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
    Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
    Complex.add_re, Complex.ofReal_re] at hre
  exact hre

theorem quadForm_herm {M : Mat Qubit} (hM : M.IsHermitian) (v : Qubit → ℂ) :
    quadForm M v =
      ((hermEigHi M * ‖((hermDiagGate M).val *ᵥ v) 0‖ ^ 2 +
        hermEigLo M * ‖((hermDiagGate M).val *ᵥ v) 1‖ ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [hermDiagGate_reconstruct hM]
  rw [quadForm_conj, quadForm_diag2]

/-- A 2×2 Hermitian matrix `M` is positive semidefinite (`0 ≤ M`) iff `0 ≤ hermEigLo M`. -/
def IsPSD2 (M : Mat Qubit) : Prop :=
  M.IsHermitian ∧ ∀ v : Qubit → ℂ, 0 ≤ (quadForm M v).re

theorem isPSD2_iff_eigLo_nonneg {M : Mat Qubit} (hM : M.IsHermitian) :
    IsPSD2 M ↔ 0 ≤ hermEigLo M := by
  constructor
  · intro ⟨_, hq⟩
    let V := hermDiagGate M
    let v : Qubit → ℂ := star V.val *ᵥ ![0, 1]
    have hv : V.val *ᵥ v = ![0, 1] := by
      rw [Matrix.mulVec_mulVec, V.2.2, Matrix.one_mulVec]
    have h0 := hq v
    rw [quadForm_herm hM v, Complex.ofReal_re, hv] at h0
    simpa using h0
  · intro hlo
    refine ⟨hM, fun v => ?_⟩
    rw [quadForm_herm hM v, Complex.ofReal_re]
    have hhi : 0 ≤ hermEigHi M := hlo.trans (hermEigLo_le_hi M)
    positivity

theorem isPSD2_iff_bloch {M : Mat Qubit} (hM : M.IsHermitian) :
    IsPSD2 M ↔ vecNorm3 (hermBloch M) ≤ hermTrace M := by
  rw [isPSD2_iff_eigLo_nonneg hM]
  unfold hermEigLo
  constructor <;> intro h <;> linarith

/-- A valid single-qubit POVM effect `0 ≤ M ≤ I`. -/
def IsEffect (M : Mat Qubit) : Prop :=
  IsPSD2 M ∧ IsPSD2 (1 - M)

theorem isEffect_iff_eigs {M : Mat Qubit} (hM : M.IsHermitian) :
    IsEffect M ↔ 0 ≤ hermEigLo M ∧ hermEigHi M ≤ 1 := by
  have h1M : (1 - M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hM]
  have htr : hermTrace (1 - M) = 2 - hermTrace M := by
    simp [hermTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hbl : hermBloch (1 - M) = -hermBloch M := by
    ext k; fin_cases k <;> (simp [hermBloch]; try ring)
  have hlo : hermEigLo (1 - M) = 1 - hermEigHi M := by
    unfold hermEigLo hermEigHi
    rw [htr, hbl, vecNorm3_neg]; ring
  rw [IsEffect, isPSD2_iff_eigLo_nonneg hM, isPSD2_iff_eigLo_nonneg h1M, hlo]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

/-- Operator norm of a 2×2 Hermitian matrix: `max(|λ₊|, |λ₋|) = (|tr M| + ‖a‖₂)/2`. -/
def hermOpNorm (M : Mat Qubit) : ℝ :=
  max |hermEigHi M| |hermEigLo M|

theorem hermOpNorm_eq (M : Mat Qubit) :
    hermOpNorm M = (|hermTrace M| + vecNorm3 (hermBloch M)) / 2 := by
  unfold hermOpNorm hermEigHi hermEigLo
  have hr : 0 ≤ vecNorm3 (hermBloch M) := vecNorm3_nonneg _
  rcases le_total 0 (hermTrace M) with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith)]
    apply max_eq_left
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_of_nonpos ht]
    have hlo : (hermTrace M - vecNorm3 (hermBloch M)) / 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hlo,
      show (-hermTrace M + vecNorm3 (hermBloch M)) / 2 =
        -((hermTrace M - vecNorm3 (hermBloch M)) / 2) by ring]
    apply max_eq_right
    rw [abs_le]
    constructor <;> linarith

theorem hermOpNorm_nonneg (M : Mat Qubit) : 0 ≤ hermOpNorm M :=
  le_max_of_le_left (abs_nonneg _)

theorem hermOpNorm_quadForm_le {M : Mat Qubit} (hM : M.IsHermitian) (v : Qubit → ℂ) :
    |(quadForm M v).re| ≤ hermOpNorm M * vecNormSq2 v := by
  rw [quadForm_herm hM v, Complex.ofReal_re, ← vecNormSq2_unitary (hermDiagGate M) v]
  unfold vecNormSq2
  have hhi : |hermEigHi M| ≤ hermOpNorm M := le_max_left _ _
  have hlo : |hermEigLo M| ≤ hermOpNorm M := le_max_right _ _
  have h0 : 0 ≤ ‖((hermDiagGate M).val *ᵥ v) 0‖ ^ 2 := sq_nonneg _
  have h1 : 0 ≤ ‖((hermDiagGate M).val *ᵥ v) 1‖ ^ 2 := sq_nonneg _
  calc |hermEigHi M * ‖((hermDiagGate M).val *ᵥ v) 0‖ ^ 2 +
          hermEigLo M * ‖((hermDiagGate M).val *ᵥ v) 1‖ ^ 2|
      ≤ |hermEigHi M * ‖((hermDiagGate M).val *ᵥ v) 0‖ ^ 2| +
        |hermEigLo M * ‖((hermDiagGate M).val *ᵥ v) 1‖ ^ 2| := abs_add_le _ _
    _ = |hermEigHi M| * ‖((hermDiagGate M).val *ᵥ v) 0‖ ^ 2 +
        |hermEigLo M| * ‖((hermDiagGate M).val *ᵥ v) 1‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1]
    _ ≤ hermOpNorm M * ‖((hermDiagGate M).val *ᵥ v) 0‖ ^ 2 +
        hermOpNorm M * ‖((hermDiagGate M).val *ᵥ v) 1‖ ^ 2 := by
        gcongr
    _ = hermOpNorm M * (‖((hermDiagGate M).val *ᵥ v) 0‖ ^ 2 +
        ‖((hermDiagGate M).val *ᵥ v) 1‖ ^ 2) := by ring

theorem hermOpNorm_add_le (A B : Mat Qubit) :
    hermOpNorm (A + B) ≤ hermOpNorm A + hermOpNorm B := by
  rw [hermOpNorm_eq, hermOpNorm_eq, hermOpNorm_eq]
  have htr : hermTrace (A + B) = hermTrace A + hermTrace B := by
    simp [hermTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
  have hbl : hermBloch (A + B) = hermBloch A + hermBloch B := by
    ext k; fin_cases k <;> simp [hermBloch] <;> ring
  rw [htr, hbl]
  have h1 := abs_add_le (hermTrace A) (hermTrace B)
  have h2 := vecNorm3_triangle (hermBloch A) (hermBloch B)
  linarith

theorem hermOpNorm_sub_triangle (A B C : Mat Qubit) :
    hermOpNorm (A - C) ≤ hermOpNorm (A - B) + hermOpNorm (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact hermOpNorm_add_le (A - B) (B - C)

/-- 2×2 Weyl eigenvalue perturbation inequality. -/
theorem weyl_eigHi (A B : Mat Qubit) :
    |hermEigHi A - hermEigHi B| ≤ hermOpNorm (A - B) := by
  rw [hermOpNorm_eq]
  have htr : hermTrace (A - B) = hermTrace A - hermTrace B := by
    simp [hermTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hbl : hermBloch (A - B) = hermBloch A - hermBloch B := by
    ext k; fin_cases k <;> (simp [hermBloch]; try ring)
  rw [htr, hbl]
  unfold hermEigHi
  rw [show (hermTrace A + vecNorm3 (hermBloch A)) / 2 -
      (hermTrace B + vecNorm3 (hermBloch B)) / 2 =
      ((hermTrace A - hermTrace B) + (vecNorm3 (hermBloch A) - vecNorm3 (hermBloch B))) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := abs_add_le (hermTrace A - hermTrace B) (vecNorm3 (hermBloch A) - vecNorm3 (hermBloch B))
  have h2 := abs_vecNorm3_sub (hermBloch A) (hermBloch B)
  linarith

theorem weyl_eigLo (A B : Mat Qubit) :
    |hermEigLo A - hermEigLo B| ≤ hermOpNorm (A - B) := by
  rw [hermOpNorm_eq]
  have htr : hermTrace (A - B) = hermTrace A - hermTrace B := by
    simp [hermTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hbl : hermBloch (A - B) = hermBloch A - hermBloch B := by
    ext k; fin_cases k <;> (simp [hermBloch]; try ring)
  rw [htr, hbl]
  unfold hermEigLo
  rw [show (hermTrace A - vecNorm3 (hermBloch A)) / 2 -
      (hermTrace B - vecNorm3 (hermBloch B)) / 2 =
      ((hermTrace A - hermTrace B) - (vecNorm3 (hermBloch A) - vecNorm3 (hermBloch B))) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := abs_sub (hermTrace A - hermTrace B) (vecNorm3 (hermBloch A) - vecNorm3 (hermBloch B))
  have h2 := abs_vecNorm3_sub (hermBloch A) (hermBloch B)
  linarith

theorem rate_perturb_le (A B : Mat Qubit) :
    |rate (hermEigHi A) (hermEigLo A) - rate (hermEigHi B) (hermEigLo B)| ≤
      2 * hermOpNorm (A - B) := by
  unfold rate
  rw [show (1 - (hermEigHi A - hermEigLo A)) - (1 - (hermEigHi B - hermEigLo B)) =
    (hermEigLo A - hermEigLo B) - (hermEigHi A - hermEigHi B) by ring]
  have h1 := abs_sub (hermEigLo A - hermEigLo B) (hermEigHi A - hermEigHi B)
  linarith [weyl_eigHi A B, weyl_eigLo A B]

/-! ### 4. Eigenvalue clipping of approximate effects (SM Sec. VIII.A) -/

def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp01_bounds (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := by
  unfold clamp01
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clamp01_dist_le {x y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |x - clamp01 x| ≤ |x - y| := by
  unfold clamp01
  rcases le_total x 0 with hx0 | hx0
  · rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0, sub_zero,
      abs_of_nonpos hx0, abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_right hx1, max_eq_right hx0, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left hx1, max_eq_right zero_le_one,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

def clipEffect (M : Mat Qubit) : Mat Qubit :=
  star (hermDiagGate M).val *
    diag2 (clamp01 (hermEigHi M)) (clamp01 (hermEigLo M)) * (hermDiagGate M).val

theorem clipEffect_hermitian (M : Mat Qubit) : (clipEffect M).IsHermitian := by
  have hd : (diag2 (clamp01 (hermEigHi M)) (clamp01 (hermEigLo M))).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, Matrix.conjTranspose_apply]
  exact hermitian_conj _ _ hd

theorem clipEffect_isEffect (M : Mat Qubit) : IsEffect (clipEffect M) := by
  have hH := clipEffect_hermitian M
  let V := hermDiagGate M
  have h1 : IsPSD2 (clipEffect M) := by
    refine ⟨hH, fun v => ?_⟩
    rw [clipEffect, quadForm_conj, quadForm_diag2, Complex.ofReal_re]
    have hb0 := (clamp01_bounds (hermEigHi M)).1
    have hb1 := (clamp01_bounds (hermEigLo M)).1
    positivity
  have h2 : IsPSD2 (1 - clipEffect M) := by
    have h1H : (1 - clipEffect M).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
    refine ⟨h1H, fun v => ?_⟩
    have hsub : 1 - clipEffect M =
        star V.val * diag2 (1 - clamp01 (hermEigHi M)) (1 - clamp01 (hermEigLo M)) * V.val := by
      have hid : (1 : Mat Qubit) = star V.val * (1 : Mat Qubit) * V.val := by
        rw [Matrix.mul_one, V.2.1]
      have hd : (1 : Mat Qubit) - diag2 (clamp01 (hermEigHi M)) (clamp01 (hermEigLo M)) =
          diag2 (1 - clamp01 (hermEigHi M)) (1 - clamp01 (hermEigLo M)) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]
      conv_lhs => rw [hid]
      unfold clipEffect
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, hd]
    rw [hsub, quadForm_conj, quadForm_diag2, Complex.ofReal_re]
    have hb0 : 0 ≤ 1 - clamp01 (hermEigHi M) := sub_nonneg.mpr (clamp01_bounds _).2
    have hb1 : 0 ≤ 1 - clamp01 (hermEigLo M) := sub_nonneg.mpr (clamp01_bounds _).2
    positivity
  exact ⟨h1, h2⟩

theorem hermOpNorm_conj_diag2 (V : Gate Qubit) (d0 d1 : ℝ) :
    hermOpNorm (star V.val * diag2 d0 d1 * V.val) = max |d0| |d1| := by
  let A := star V.val * diag2 d0 d1 * V.val
  have hA : A.IsHermitian := by
    have hd : (diag2 d0 d1).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, Matrix.conjTranspose_apply]
    exact hermitian_conj _ _ hd
  have htr : hermTrace A = d0 + d1 := by
    have ht : A.trace = (diag2 d0 d1).trace := by
      calc (star V.val * diag2 d0 d1 * V.val).trace
          = (V.val * (star V.val * diag2 d0 d1)).trace := Matrix.trace_mul_comm _ _
        _ = ((V.val * star V.val) * diag2 d0 d1).trace := by rw [Matrix.mul_assoc]
        _ = (diag2 d0 d1).trace := by rw [V.2.2, Matrix.one_mul]
    rw [hermTrace, ht]
    simp [diag2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hsq : (A * A).trace = (diag2 d0 d1 * diag2 d0 d1).trace := by
    have hmul : A * A = star V.val * (diag2 d0 d1 * diag2 d0 d1) * V.val := by
      dsimp only [A]
      calc star V.val * diag2 d0 d1 * V.val * (star V.val * diag2 d0 d1 * V.val)
          = star V.val * diag2 d0 d1 * (V.val * star V.val) * diag2 d0 d1 * V.val := by
            simp only [Matrix.mul_assoc]
        _ = star V.val * (diag2 d0 d1 * diag2 d0 d1) * V.val := by
            rw [V.2.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, V.2.2, Matrix.one_mul]
  have htr2 : (A * A).trace.re = (hermTrace A ^ 2 + vecNormSq3 (hermBloch A)) / 2 := by
    have hA' := hermitian_eq_pauliCombo hA
    conv_lhs => rw [hA']
    simp only [pauliCombo, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    have htrP : ∀ a b : PLabel, (pauli a * pauli b).trace = if a = b then 2 else 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        (simp [pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
          Complex.I_mul_I]; try norm_num)
    simp only [htrP, ↓reduceIte, Fin.isValue]
    simp [vecNormSq3, Complex.add_re, Complex.mul_re]
    ring
  have hd2 : (diag2 d0 d1 * diag2 d0 d1).trace.re = d0 ^ 2 + d1 ^ 2 := by
    simp [diag2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hbn : vecNorm3 (hermBloch A) = |d0 - d1| := by
    have h1 : vecNormSq3 (hermBloch A) = (d0 - d1) ^ 2 := by
      have hre := congrArg Complex.re hsq
      rw [htr2, hd2, htr] at hre
      linarith
    rw [vecNorm3, h1, Real.sqrt_sq_eq_abs]
  rw [hermOpNorm_eq, htr, hbn]
  rcases le_total d0 d1 with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total 0 (d0 + d1) with hs | hs
    · rw [abs_of_nonneg hs]
      have hd1 : 0 ≤ d1 := by linarith
      have hle : |d0| ≤ |d1| := by rw [abs_of_nonneg hd1, abs_le]; constructor <;> linarith
      rw [show (d0 + d1 + -(d0 - d1)) / 2 = d1 by ring]
      conv_lhs => rw [← abs_of_nonneg hd1]
      exact (max_eq_right hle).symm
    · rw [abs_of_nonpos hs]
      have hd0 : d0 ≤ 0 := by linarith
      have hle : |d1| ≤ |d0| := by rw [abs_of_nonpos hd0, abs_le]; constructor <;> linarith
      rw [show (-(d0 + d1) + -(d0 - d1)) / 2 = -d0 by ring]
      conv_lhs => rw [← abs_of_nonpos hd0]
      exact (max_eq_left hle).symm
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total 0 (d0 + d1) with hs | hs
    · rw [abs_of_nonneg hs]
      have hd0 : 0 ≤ d0 := by linarith
      have hle : |d1| ≤ |d0| := by rw [abs_of_nonneg hd0, abs_le]; constructor <;> linarith
      rw [show (d0 + d1 + (d0 - d1)) / 2 = d0 by ring]
      conv_lhs => rw [← abs_of_nonneg hd0]
      exact (max_eq_left hle).symm
    · rw [abs_of_nonpos hs]
      have hd1 : d1 ≤ 0 := by linarith
      have hle : |d0| ≤ |d1| := by rw [abs_of_nonpos hd1, abs_le]; constructor <;> linarith
      rw [show (-(d0 + d1) + (d0 - d1)) / 2 = -d1 by ring]
      conv_lhs => rw [← abs_of_nonpos hd1]
      exact (max_eq_right hle).symm

/-- Weyl clipping theorem (SM Sec. VIII.A): approximating a valid effect `M₀` within
operator norm `ν/2` and clipping eigenvalues to `[0,1]` gives a valid effect within
operator norm `ν` of `M₀`, and changes `γ_eff` by at most `2ν`. -/
theorem weyl_clip_effect {M₀ M1 : Mat Qubit} {ν : ℝ}
    (hM₀ : IsEffect M₀) (hM1 : M1.IsHermitian) (happrox : hermOpNorm (M₀ - M1) ≤ ν / 2) :
    IsEffect (clipEffect M1) ∧
    hermOpNorm (M1 - clipEffect M1) ≤ ν / 2 ∧
    hermOpNorm (M₀ - clipEffect M1) ≤ ν ∧
    |rate (hermEigHi M₀) (hermEigLo M₀) -
      rate (hermEigHi (clipEffect M1)) (hermEigLo (clipEffect M1))| ≤ 2 * ν := by
  have heigs := (isEffect_iff_eigs hM₀.1.1).mp hM₀
  have hlo0 : 0 ≤ hermEigLo M₀ := heigs.1
  have hhi0 : hermEigHi M₀ ≤ 1 := heigs.2
  have hle0 : hermEigLo M₀ ≤ hermEigHi M₀ := hermEigLo_le_hi M₀
  have hsub : M1 - clipEffect M1 =
      star (hermDiagGate M1).val *
        diag2 (hermEigHi M1 - clamp01 (hermEigHi M1))
              (hermEigLo M1 - clamp01 (hermEigLo M1)) * (hermDiagGate M1).val := by
    conv_lhs => arg 1; rw [hermDiagGate_reconstruct hM1]
    unfold clipEffect
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag2]
  have hclip_dist : hermOpNorm (M1 - clipEffect M1) ≤ ν / 2 := by
    rw [hsub, hermOpNorm_conj_diag2]
    apply max_le
    · calc |hermEigHi M1 - clamp01 (hermEigHi M1)|
          ≤ |hermEigHi M1 - hermEigHi M₀| := clamp01_dist_le (hlo0.trans hle0) hhi0
        _ = |hermEigHi M₀ - hermEigHi M1| := abs_sub_comm _ _
        _ ≤ hermOpNorm (M₀ - M1) := weyl_eigHi M₀ M1
        _ ≤ ν / 2 := happrox
    · calc |hermEigLo M1 - clamp01 (hermEigLo M1)|
          ≤ |hermEigLo M1 - hermEigLo M₀| := clamp01_dist_le hlo0 (hle0.trans hhi0)
        _ = |hermEigLo M₀ - hermEigLo M1| := abs_sub_comm _ _
        _ ≤ hermOpNorm (M₀ - M1) := weyl_eigLo M₀ M1
        _ ≤ ν / 2 := happrox
  have htot : hermOpNorm (M₀ - clipEffect M1) ≤ ν := by
    calc hermOpNorm (M₀ - clipEffect M1)
        ≤ hermOpNorm (M₀ - M1) + hermOpNorm (M1 - clipEffect M1) :=
          hermOpNorm_sub_triangle M₀ M1 (clipEffect M1)
      _ ≤ ν / 2 + ν / 2 := add_le_add happrox hclip_dist
      _ = ν := by ring
  refine ⟨clipEffect_isEffect M1, hclip_dist, htot, ?_⟩
  exact (rate_perturb_le M₀ (clipEffect M1)).trans (by linarith)

/-! ### 5. Single-qubit CPTP channels, Bloch affine map, and nonunitality -/

structure QubitChannel where
  krausNum : ℕ
  kraus : Fin krausNum → Mat Qubit
  tp : ∑ k, star (kraus k) * kraus k = 1


def QubitChannel.apply (N : QubitChannel) (ρ : Mat Qubit) : Mat Qubit :=
  ∑ k, N.kraus k * ρ * star (N.kraus k)

def QubitChannel.adjoint (N : QubitChannel) (A : Mat Qubit) : Mat Qubit :=
  ∑ k, star (N.kraus k) * A * N.kraus k

def QubitChannel.effect0 (N : QubitChannel) : Mat Qubit := N.adjoint (projBit false)

def QubitChannel.effect1 (N : QubitChannel) : Mat Qubit := N.adjoint (projBit true)

def QubitChannel.eigHi (N : QubitChannel) : ℝ := hermEigHi N.effect0

def QubitChannel.eigLo (N : QubitChannel) : ℝ := hermEigLo N.effect0

def QubitChannel.effRate (N : QubitChannel) : ℝ := rate N.eigHi N.eigLo

def QubitChannel.effBias (N : QubitChannel) : ℝ := bias N.eigHi N.eigLo

def QubitChannel.diagGate (N : QubitChannel) : Gate Qubit := hermDiagGate N.effect0

def QubitChannel.IsUnital (N : QubitChannel) : Prop := N.apply 1 = 1

theorem channel_trace_apply (N : QubitChannel) (ρ : Mat Qubit) :
    (N.apply ρ).trace = ρ.trace := by
  unfold QubitChannel.apply
  rw [Matrix.trace_sum]
  calc ∑ k, (N.kraus k * ρ * star (N.kraus k)).trace
      = ∑ k, (star (N.kraus k) * (N.kraus k * ρ)).trace := by
        apply sum_congr rfl; intro k _; exact Matrix.trace_mul_comm _ _
    _ = ∑ k, ((star (N.kraus k) * N.kraus k) * ρ).trace := by
        apply sum_congr rfl; intro k _; rw [Matrix.mul_assoc]
    _ = ((∑ k, star (N.kraus k) * N.kraus k) * ρ).trace := by
        rw [← Matrix.trace_sum, ← Matrix.sum_mul]
    _ = ρ.trace := by rw [N.tp, Matrix.one_mul]

theorem channel_trace_adjoint_duality (N : QubitChannel) (ρ A : Mat Qubit) :
    (N.apply ρ * A).trace = (ρ * N.adjoint A).trace := by
  unfold QubitChannel.apply QubitChannel.adjoint
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply sum_congr rfl
  intro k _
  calc (N.kraus k * ρ * star (N.kraus k) * A).trace
      = (ρ * star (N.kraus k) * A * N.kraus k).trace := by
        rw [show N.kraus k * ρ * star (N.kraus k) * A =
          N.kraus k * (ρ * star (N.kraus k) * A) by simp only [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm]
    _ = (ρ * (star (N.kraus k) * A * N.kraus k)).trace := by
        simp only [Matrix.mul_assoc]

theorem channel_adjoint_one (N : QubitChannel) : N.adjoint 1 = 1 := by
  unfold QubitChannel.adjoint
  simp only [Matrix.mul_one]
  exact N.tp

theorem channel_effect0_add_effect1 (N : QubitChannel) : N.effect0 + N.effect1 = 1 := by
  unfold QubitChannel.effect0 QubitChannel.effect1 QubitChannel.adjoint
  rw [← Finset.sum_add_distrib]
  have h : ∀ k, star (N.kraus k) * projBit false * N.kraus k +
      star (N.kraus k) * projBit true * N.kraus k = star (N.kraus k) * N.kraus k := by
    intro k
    rw [← Matrix.add_mul, ← Matrix.mul_add, projBit_add, Matrix.mul_one]
  simp_rw [h]
  exact N.tp

private theorem sum_mulVec_apply {ι : Type*} (s : Finset ι) (M : ι → Mat Qubit) (v : Qubit → ℂ) :
    (∑ k ∈ s, M k) *ᵥ v = ∑ k ∈ s, M k *ᵥ v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem dotProduct_sum_right {ι : Type*} (s : Finset ι) (u : Qubit → ℂ)
    (f : ι → Qubit → ℂ) :
    dotProduct u (∑ k ∈ s, f k) = ∑ k ∈ s, dotProduct u (f k) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem channel_apply_isPSD2 (N : QubitChannel) {ρ : Mat Qubit} (hρ : IsPSD2 ρ) :
    IsPSD2 (N.apply ρ) := by
  refine ⟨?_, fun v => ?_⟩
  · unfold QubitChannel.apply
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    apply sum_congr rfl; intro k _
    have h := hermitian_conj (star (N.kraus k)) ρ hρ.1
    rw [star_star] at h
    exact h
  · unfold QubitChannel.apply quadForm
    rw [sum_mulVec_apply, dotProduct_sum_right, Complex.re_sum]
    apply sum_nonneg; intro k _
    have hk : dotProduct (star v) ((N.kraus k * ρ * star (N.kraus k)) *ᵥ v) =
        quadForm ρ (star (N.kraus k) *ᵥ v) := by
      have h := quadForm_conj (star (N.kraus k)) ρ v
      rw [star_star] at h
      exact h
    rw [hk]
    exact hρ.2 _

theorem channel_adjoint_isPSD2 (N : QubitChannel) {A : Mat Qubit} (hA : IsPSD2 A) :
    IsPSD2 (N.adjoint A) := by
  refine ⟨?_, fun v => ?_⟩
  · unfold QubitChannel.adjoint
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    apply sum_congr rfl; intro k _
    exact hermitian_conj (N.kraus k) A hA.1
  · unfold QubitChannel.adjoint quadForm
    rw [sum_mulVec_apply, dotProduct_sum_right, Complex.re_sum]
    apply sum_nonneg; intro k _
    rw [show dotProduct (star v) ((star (N.kraus k) * A * N.kraus k) *ᵥ v) =
      quadForm (star (N.kraus k) * A * N.kraus k) v from rfl, quadForm_conj]
    exact hA.2 _

theorem projBit_isPSD2 (b : Bool) : IsPSD2 (projBit b) := by
  refine ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, projBit_star]
  · cases b
    · have h : projBit false = diag2 1 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [projBit, diag2]
      rw [h, quadForm_diag2, Complex.ofReal_re]; positivity
    · have h : projBit true = diag2 0 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [projBit, diag2]
      rw [h, quadForm_diag2, Complex.ofReal_re]; positivity

theorem channel_effect0_isEffect (N : QubitChannel) : IsEffect N.effect0 := by
  refine ⟨(channel_adjoint_isPSD2 N) (projBit_isPSD2 false), ?_⟩
  have h1 : 1 - N.effect0 = N.effect1 := by
    have h := (channel_effect0_add_effect1 N)
    exact eq_sub_of_add_eq' h |>.symm
  rw [h1]
  exact (channel_adjoint_isPSD2 N) (projBit_isPSD2 true)

theorem channel_eig_bounds (N : QubitChannel) :
    0 ≤ N.eigLo ∧ N.eigLo ≤ N.eigHi ∧ N.eigHi ≤ 1 := by
  have h := (isEffect_iff_eigs (channel_effect0_isEffect N).1.1).mp (channel_effect0_isEffect N)
  exact ⟨h.1, hermEigLo_le_hi _, h.2⟩

theorem channel_effRate_bounds (N : QubitChannel) :
    0 ≤ N.effRate ∧ N.effRate ≤ 1 ∧ 0 ≤ N.effBias ∧ N.effBias ≤ 1 ∧
    N.effRate * N.effBias = N.eigLo := by
  have hb := (channel_eig_bounds N)
  exact rate_bounds hb.1 hb.2.1 hb.2.2

/-- Nonunital channels have strictly positive effective rate `γ_eff > 0` (SM Sec. VIII.A). -/
theorem channel_nonunital_effRate_pos (N : QubitChannel) (hnu : ¬ N.IsUnital) :
    0 < N.effRate := by
  by_contra hle
  push_neg at hle
  have hb := (channel_eig_bounds N)
  have hrate0 : N.effRate = 0 := le_antisymm hle ((channel_effRate_bounds N)).1
  have hhi1 : N.eigHi = 1 := by unfold QubitChannel.effRate rate at hrate0; linarith [hb.1, hb.2.2]
  have hlo0 : N.eigLo = 0 := by unfold QubitChannel.effRate rate at hrate0; linarith [hb.1, hb.2.2]
  let V := N.diagGate
  let ρ0 : Mat Qubit := star V.val * projBit false * V.val
  let ρ1 : Mat Qubit := star V.val * projBit true * V.val
  have hρ0_psd : IsPSD2 ρ0 :=
    ⟨hermitian_conj V.val (projBit false) (projBit_isPSD2 false).1,
      fun v => by rw [show quadForm ρ0 v = quadForm (projBit false) (V.val *ᵥ v) from
        quadForm_conj V.val (projBit false) v]; exact (projBit_isPSD2 false).2 _⟩
  have hρ1_psd : IsPSD2 ρ1 :=
    ⟨hermitian_conj V.val (projBit true) (projBit_isPSD2 true).1,
      fun v => by rw [show quadForm ρ1 v = quadForm (projBit true) (V.val *ᵥ v) from
        quadForm_conj V.val (projBit true) v]; exact (projBit_isPSD2 true).2 _⟩
  have hρ0_tr : ρ0.trace = 1 := by
    calc (star V.val * projBit false * V.val).trace
        = (V.val * (star V.val * projBit false)).trace := Matrix.trace_mul_comm _ _
      _ = ((V.val * star V.val) * projBit false).trace := by rw [Matrix.mul_assoc]
      _ = (projBit false).trace := by rw [V.2.2, Matrix.one_mul]
      _ = 1 := by simp [projBit, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hρ1_tr : ρ1.trace = 1 := by
    calc (star V.val * projBit true * V.val).trace
        = (V.val * (star V.val * projBit true)).trace := Matrix.trace_mul_comm _ _
      _ = ((V.val * star V.val) * projBit true).trace := by rw [Matrix.mul_assoc]
      _ = (projBit true).trace := by rw [V.2.2, Matrix.one_mul]
      _ = 1 := by simp [projBit, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hρsum : ρ0 + ρ1 = 1 := by
    dsimp only [ρ0, ρ1]
    rw [← Matrix.add_mul, ← Matrix.mul_add, projBit_add, Matrix.mul_one, V.2.1]
  have hdiag : V.val * N.effect0 * star V.val = projBit false := by
    have hd := hermDiagGate_diag (channel_effect0_isEffect N).1.1
    change V.val * N.effect0 * star V.val = diag2 N.eigHi N.eigLo at hd
    rw [hd, hhi1, hlo0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, projBit]
  have hout0_00 : (N.apply ρ0) 0 0 = 1 := by
    have h1 : (N.apply ρ0 * projBit false).trace = (N.apply ρ0) 0 0 := by
      simp [projBit, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← h1, (channel_trace_adjoint_duality N)]
    change (ρ0 * N.effect0).trace = 1
    calc (star V.val * projBit false * V.val * N.effect0).trace
        = (projBit false * (V.val * N.effect0 * star V.val)).trace := by
          rw [show star V.val * projBit false * V.val * N.effect0 =
            star V.val * (projBit false * V.val * N.effect0) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (projBit false * projBit false).trace := by rw [hdiag]
      _ = 1 := by simp [projBit, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hout1_00 : (N.apply ρ1) 0 0 = 0 := by
    have h1 : (N.apply ρ1 * projBit false).trace = (N.apply ρ1) 0 0 := by
      simp [projBit, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← h1, (channel_trace_adjoint_duality N)]
    change (ρ1 * N.effect0).trace = 0
    calc (star V.val * projBit true * V.val * N.effect0).trace
        = (projBit true * (V.val * N.effect0 * star V.val)).trace := by
          rw [show star V.val * projBit true * V.val * N.effect0 =
            star V.val * (projBit true * V.val * N.effect0) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (projBit true * projBit false).trace := by rw [hdiag]
      _ = 0 := by simp [projBit, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hout0 : N.apply ρ0 = projBit false := by
    have hpsd := (channel_apply_isPSD2 N) hρ0_psd
    have htr : (N.apply ρ0).trace = 1 := by rw [(channel_trace_apply N), hρ0_tr]
    have h11 : (N.apply ρ0) 1 1 = 0 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hout0_00] at htr
      exact htr
    have hbl := (isPSD2_iff_bloch hpsd.1).mp hpsd
    have htr_re : hermTrace (N.apply ρ0) = 1 := by rw [hermTrace, htr]; simp
    have h01_sq : (2 * ((N.apply ρ0) 0 1).re) ^ 2 + (-2 * ((N.apply ρ0) 0 1).im) ^ 2 + 1 ^ 2 ≤ 1 ^ 2 := by
      have hsq : vecNormSq3 (hermBloch (N.apply ρ0)) ≤ hermTrace (N.apply ρ0) ^ 2 := by
        rw [← vecNorm3_sq]
        nlinarith [vecNorm3_nonneg (hermBloch (N.apply ρ0)), hbl]
      rw [htr_re] at hsq
      simpa [vecNormSq3, hermBloch, hout0_00, h11] using hsq
    have h01 : (N.apply ρ0) 0 1 = 0 := by
      apply Complex.ext <;> simp <;> nlinarith [sq_nonneg ((N.apply ρ0) 0 1).re,
        sq_nonneg ((N.apply ρ0) 0 1).im]
    have h10 : (N.apply ρ0) 1 0 = 0 := by
      have h := congrArg (fun A : Mat Qubit => A 1 0) hpsd.1
      simpa [Matrix.conjTranspose_apply, h01] using h.symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [projBit, hout0_00, h11, h01, h10]
  have hout1 : N.apply ρ1 = projBit true := by
    have hpsd := (channel_apply_isPSD2 N) hρ1_psd
    have htr : (N.apply ρ1).trace = 1 := by rw [(channel_trace_apply N), hρ1_tr]
    have h11 : (N.apply ρ1) 1 1 = 1 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hout1_00] at htr
      exact htr
    have hbl := (isPSD2_iff_bloch hpsd.1).mp hpsd
    have htr_re : hermTrace (N.apply ρ1) = 1 := by rw [hermTrace, htr]; simp
    have h01_sq : (2 * ((N.apply ρ1) 0 1).re) ^ 2 + (-2 * ((N.apply ρ1) 0 1).im) ^ 2 + (-1) ^ 2 ≤ 1 ^ 2 := by
      have hsq : vecNormSq3 (hermBloch (N.apply ρ1)) ≤ hermTrace (N.apply ρ1) ^ 2 := by
        rw [← vecNorm3_sq]
        nlinarith [vecNorm3_nonneg (hermBloch (N.apply ρ1)), hbl]
      rw [htr_re] at hsq
      simpa [vecNormSq3, hermBloch, hout1_00, h11] using hsq
    have h01 : (N.apply ρ1) 0 1 = 0 := by
      apply Complex.ext <;> simp <;> nlinarith [sq_nonneg ((N.apply ρ1) 0 1).re,
        sq_nonneg ((N.apply ρ1) 0 1).im]
    have h10 : (N.apply ρ1) 1 0 = 0 := by
      have h := congrArg (fun A : Mat Qubit => A 1 0) hpsd.1
      simpa [Matrix.conjTranspose_apply, h01] using h.symm
    ext i j; fin_cases i <;> fin_cases j <;> simp [projBit, hout1_00, h11, h01, h10]
  apply hnu
  unfold QubitChannel.IsUnital
  have hlin : N.apply (ρ0 + ρ1) = N.apply ρ0 + N.apply ρ1 := by
    unfold QubitChannel.apply
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl; intro k _
    rw [Matrix.mul_add, Matrix.add_mul]
  conv_lhs => rw [← hρsum]
  rw [hlin, hout0, hout1, projBit_add]

/-! ### 6. Bloch affine representation `u ↦ A u + t` (SM Sec. VIII.B) -/

def blochState (u : Fin 3 → ℝ) : Mat Qubit := pauliCombo 1 u

def QubitChannel.blochShift (N : QubitChannel) : Fin 3 → ℝ :=
  fun j => ((1 / 2 : ℝ) * (N.apply 1 * pauli j.succ).trace.re)

def QubitChannel.blochMatrix (N : QubitChannel) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k => (1 / 2 : ℝ) * (N.apply (pauli k.succ) * pauli j.succ).trace.re

theorem channel_apply_hermitian (N : QubitChannel) {M : Mat Qubit} (hM : M.IsHermitian) :
    (N.apply M).IsHermitian := by
  unfold QubitChannel.apply
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  apply sum_congr rfl; intro k _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM]
  simp [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

theorem channel_apply_add (N : QubitChannel) (A B : Mat Qubit) :
    N.apply (A + B) = N.apply A + N.apply B := by
  unfold QubitChannel.apply; rw [← Finset.sum_add_distrib]
  apply sum_congr rfl; intro k _; rw [Matrix.mul_add, Matrix.add_mul]

theorem channel_apply_smul (N : QubitChannel) (c : ℂ) (A : Mat Qubit) :
    N.apply (c • A) = c • N.apply A := by
  unfold QubitChannel.apply; rw [Finset.smul_sum]
  apply sum_congr rfl; intro k _; rw [Matrix.mul_smul, Matrix.smul_mul]

theorem blochState_hermitian (u : Fin 3 → ℝ) : (blochState u).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [blochState, pauliCombo, pauli, Matrix.conjTranspose_apply]; try ring)

theorem blochState_isPSD2 {u : Fin 3 → ℝ} (hu : vecNormSq3 u ≤ 1) :
    IsPSD2 (blochState u) := by
  rw [isPSD2_iff_bloch (blochState_hermitian u)]
  unfold blochState
  rw [hermTrace_pauliCombo, hermBloch_pauliCombo]
  exact Real.sqrt_le_one.mpr hu

theorem channel_apply_blochState (N : QubitChannel) (u : Fin 3 → ℝ) :
    N.apply (blochState u) = blochState (N.blochMatrix *ᵥ u + N.blochShift) := by
  have hH : (N.apply (blochState u)).IsHermitian :=
    (channel_apply_hermitian N) (blochState_hermitian u)
  rw [hermitian_eq_pauliCombo hH]
  unfold blochState
  apply congrArg₂ pauliCombo
  · unfold hermTrace
    rw [(channel_trace_apply N)]
    have ht : (pauliCombo 1 u).trace = 1 := by
      simp [pauliCombo, pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
    rw [ht]; simp
  · ext j
    have hH' : (N.apply (pauliCombo 1 u)).IsHermitian := hH
    rw [hermBloch_eq_trace hH' j]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      QubitChannel.blochMatrix, QubitChannel.blochShift, Matrix.of_apply, pauliCombo, pauli_zero]
    rw [(channel_apply_smul N), (channel_apply_add N), (channel_apply_add N), (channel_apply_add N),
      (channel_apply_smul N), (channel_apply_smul N), (channel_apply_smul N), (channel_apply_smul N)]
    have hs1 : (Fin.succ 0 : PLabel) = 1 := rfl
    have hs2 : (Fin.succ 1 : PLabel) = 2 := rfl
    have hs3 : (Fin.succ 2 : PLabel) = 3 := rfl
    rw [hs1, hs2, hs3]
    simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      Complex.add_re, Complex.mul_re, Complex.smul_re, Complex.ofReal_re, Complex.ofReal_im,
      smul_eq_mul, Complex.one_re, Complex.one_im]
    ring

theorem projBit_false_eq_pauli :
    projBit false = ((1 / 2 : ℝ) : ℂ) • (pauli 0 + pauli 3) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [projBit, pauli]; try norm_num)

/-- SM Eq. (S58): `M₀ = (1/2)[(1 + t_z) I + a · σ]`, `γ_eff = 1 - ‖a‖₂`,
and `γ_eff q = (γ_eff + t_z)/2`, where `a = Aᵀ e_z`. -/
theorem channel_bloch_effect0_params (N : QubitChannel) :
    hermTrace N.effect0 = 1 + N.blochShift 2 ∧
    hermBloch N.effect0 = (fun k => N.blochMatrix 2 k) ∧
    N.effRate = 1 - vecNorm3 (fun k => N.blochMatrix 2 k) ∧
    N.effRate * N.effBias = (N.effRate + N.blochShift 2) / 2 := by
  have htr : hermTrace N.effect0 = 1 + N.blochShift 2 := by
    unfold hermTrace QubitChannel.effect0 QubitChannel.blochShift
    have h1 : (N.adjoint (projBit false)).trace = (N.apply 1 * projBit false).trace := by
      have h := (channel_trace_adjoint_duality N) 1 (projBit false)
      rw [Matrix.one_mul] at h; exact h.symm
    rw [h1, projBit_false_eq_pauli, Matrix.mul_smul, Matrix.mul_add,
      Matrix.trace_smul, Matrix.trace_add, pauli_zero, Matrix.mul_one, (channel_trace_apply N)]
    have ht1 : (1 : Mat Qubit).trace = 2 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [ht1]
    simp [Complex.add_re, Complex.mul_re]
    ring
  have hbl : hermBloch N.effect0 = fun k => N.blochMatrix 2 k := by
    ext k
    rw [hermBloch_eq_trace (channel_effect0_isEffect N).1.1 k]
    unfold QubitChannel.effect0 QubitChannel.blochMatrix
    simp only [Matrix.of_apply]
    have h1 : (N.adjoint (projBit false) * pauli k.succ).trace =
        (N.apply (pauli k.succ) * projBit false).trace := by
      rw [Matrix.trace_mul_comm, (channel_trace_adjoint_duality N)]
    rw [h1, projBit_false_eq_pauli, Matrix.mul_smul, Matrix.mul_add,
      Matrix.trace_smul, Matrix.trace_add, pauli_zero, Matrix.mul_one, (channel_trace_apply N)]
    have htp : (pauli k.succ).trace = 0 := by
      fin_cases k <;> simp [pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [htp, zero_add]
    simp [Complex.mul_re]
  have hrate : N.effRate = 1 - vecNorm3 (fun k => N.blochMatrix 2 k) := by
    unfold QubitChannel.effRate rate QubitChannel.eigHi QubitChannel.eigLo
    rw [hermEig_diff, hbl]
  have hbias : N.effRate * N.effBias = (N.effRate + N.blochShift 2) / 2 := by
    rw [((channel_effRate_bounds N)).2.2.2.2]
    unfold QubitChannel.eigLo hermEigLo
    rw [htr, hbl, hrate]; ring
  exact ⟨htr, hbl, hrate, hbias⟩

/-- Positivity on opposite unit inputs `±u` gives `‖Au‖₂² + ‖t‖₂² ≤ 1` (SM line 570). -/
theorem channel_bloch_contraction_sq (N : QubitChannel) (u : Fin 3 → ℝ) (hu : vecNormSq3 u ≤ 1) :
    vecNormSq3 (N.blochMatrix *ᵥ u) + vecNormSq3 N.blochShift ≤ 1 := by
  have hneg : vecNormSq3 (-u) ≤ 1 := by
    simpa [vecNormSq3] using hu
  have hpos1 : IsPSD2 (blochState (N.blochMatrix *ᵥ u + N.blochShift)) := by
    rw [← (channel_apply_blochState N) u]
    exact (channel_apply_isPSD2 N) (blochState_isPSD2 hu)
  have hpos2 : IsPSD2 (blochState (-(N.blochMatrix *ᵥ u) + N.blochShift)) := by
    have h1 : N.blochMatrix *ᵥ (-u) = -(N.blochMatrix *ᵥ u) := by
      simp [Matrix.mulVec_neg]
    rw [← h1, ← (channel_apply_blochState N) (-u)]
    exact (channel_apply_isPSD2 N) (blochState_isPSD2 hneg)
  have hb1 : vecNormSq3 (N.blochMatrix *ᵥ u + N.blochShift) ≤ 1 := by
    have h := (isPSD2_iff_bloch (blochState_hermitian _)).mp hpos1
    unfold blochState at h
    rw [hermTrace_pauliCombo, hermBloch_pauliCombo] at h
    rw [← vecNorm3_sq]
    nlinarith [vecNorm3_nonneg (N.blochMatrix *ᵥ u + N.blochShift)]
  have hb2 : vecNormSq3 (-(N.blochMatrix *ᵥ u) + N.blochShift) ≤ 1 := by
    have h := (isPSD2_iff_bloch (blochState_hermitian _)).mp hpos2
    unfold blochState at h
    rw [hermTrace_pauliCombo, hermBloch_pauliCombo] at h
    rw [← vecNorm3_sq]
    nlinarith [vecNorm3_nonneg (-(N.blochMatrix *ᵥ u) + N.blochShift)]
  have hpar : vecNormSq3 (N.blochMatrix *ᵥ u + N.blochShift) +
      vecNormSq3 (-(N.blochMatrix *ᵥ u) + N.blochShift) =
      2 * (vecNormSq3 (N.blochMatrix *ᵥ u) + vecNormSq3 N.blochShift) := by
    simp [vecNormSq3]; ring
  linarith

/-- SM Eq. (S59): `γ_eff ≥ 1 - √(1 - ‖t‖₂²)`. -/
theorem channel_effRate_ge_shift_bound (N : QubitChannel) :
    1 - Real.sqrt (1 - vecNormSq3 N.blochShift) ≤ N.effRate := by
  rw [((channel_bloch_effect0_params N)).2.2.1]
  have htsq : vecNormSq3 N.blochShift ≤ 1 := by
    have h := (channel_bloch_contraction_sq N) 0 (by simp [vecNormSq3])
    simpa [vecNormSq3] using h
  let a : Fin 3 → ℝ := fun k => N.blochMatrix 2 k
  suffices ha : vecNorm3 a ≤ Real.sqrt (1 - vecNormSq3 N.blochShift) by linarith
  by_cases hr : vecNorm3 a = 0
  · rw [hr]; exact Real.sqrt_nonneg _
  · let u : Fin 3 → ℝ := fun k => a k / vecNorm3 a
    have hu : vecNormSq3 u ≤ 1 := by
      have h1 : vecNormSq3 u = 1 := by
        unfold vecNormSq3 u
        have hsq := vecNorm3_sq a
        field_simp [hr]
        unfold vecNormSq3 at hsq; linarith
      linarith
    have hcon := (channel_bloch_contraction_sq N) u hu
    have h2 : (N.blochMatrix *ᵥ u) 2 = vecNorm3 a := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, u]
      have hsq := vecNorm3_sq a
      change a 0 * (a 0 / vecNorm3 a) + a 1 * (a 1 / vecNorm3 a) + a 2 * (a 2 / vecNorm3 a) =
        vecNorm3 a
      field_simp [hr]
      unfold vecNormSq3 at hsq; linarith
    have hle : vecNorm3 a ^ 2 ≤ vecNormSq3 (N.blochMatrix *ᵥ u) := by
      rw [← h2]
      unfold vecNormSq3
      nlinarith [sq_nonneg ((N.blochMatrix *ᵥ u) 0), sq_nonneg ((N.blochMatrix *ᵥ u) 1)]
    have hle' : vecNorm3 a ^ 2 ≤ 1 - vecNormSq3 N.blochShift := by linarith
    rw [← Real.sqrt_sq (vecNorm3_nonneg a)]
    exact Real.sqrt_le_sqrt hle'


/-! ### 7. Canonical channel examples (SM Sec. VIII.B) -/

def ampDampChannel (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : QubitChannel where
  krausNum := 2
  kraus := ![!![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)], !![0, (Real.sqrt γ : ℂ); 0, 0]]
  tp := by
    have hsq1 : Real.sqrt (1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt h0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply]
    have hre : ((Real.sqrt (1 - γ) : ℂ) * (Real.sqrt (1 - γ) : ℂ) +
        (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← sq, hsq1, hsq2,
        ← Complex.ofReal_add]
      norm_num
    exact hre

theorem ampDampChannel_params (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (ampDampChannel γ h0 h1).effect0 = !![1, 0; 0, (γ : ℂ)] ∧
    (ampDampChannel γ h0 h1).effRate = γ ∧
    (0 < γ → (ampDampChannel γ h0 h1).effBias = 1) := by
  have heff : (ampDampChannel γ h0 h1).effect0 = !![1, 0; 0, (γ : ℂ)] := by
    have hsq2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt h0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [QubitChannel.effect0, QubitChannel.adjoint, ampDampChannel, projBit,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply]
    rw [← Complex.ofReal_mul, ← sq, hsq2]
  have htr : hermTrace (ampDampChannel γ h0 h1).effect0 = 1 + γ := by
    rw [heff]; simp [hermTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hbl : hermBloch (ampDampChannel γ h0 h1).effect0 = ![0, 0, 1 - γ] := by
    rw [heff]; ext k; fin_cases k <;> simp [hermBloch]
  have hn : vecNorm3 (hermBloch (ampDampChannel γ h0 h1).effect0) = 1 - γ := by
    rw [hbl, vecNorm3, vecNormSq3]
    simp [Real.sqrt_sq (sub_nonneg.mpr h1)]
  have hhi : (ampDampChannel γ h0 h1).eigHi = 1 := by
    unfold QubitChannel.eigHi hermEigHi; rw [htr, hn]; ring
  have hlo : (ampDampChannel γ h0 h1).eigLo = γ := by
    unfold QubitChannel.eigLo hermEigLo; rw [htr, hn]; ring
  refine ⟨heff, ?_, fun hpos => ?_⟩
  · unfold QubitChannel.effRate rate; rw [hhi, hlo]; ring
  · unfold QubitChannel.effBias; rw [hhi, hlo]; exact (damping hpos).2

def genAmpDampChannel (γ s : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : QubitChannel where
  krausNum := 4
  kraus :=
    ![((Real.sqrt s : ℂ) • !![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)]),
      ((Real.sqrt s : ℂ) • !![0, (Real.sqrt γ : ℂ); 0, 0]),
      ((Real.sqrt (1 - s) : ℂ) • !![(Real.sqrt (1 - γ) : ℂ), 0; 0, 1]),
      ((Real.sqrt (1 - s) : ℂ) • !![0, 0; (Real.sqrt γ : ℂ), 0])]
  tp := by
    have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0
    have hsq1γ : Real.sqrt (1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
    have hsqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
    have hsq1s : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
    rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply]
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, add_zero, zero_mul, Complex.one_re]
        nlinarith [hsqγ, hsq1γ, hsqs, hsq1s]
      · simp
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, add_zero, zero_mul, Complex.one_re]
        nlinarith [hsqγ, hsq1γ, hsqs, hsq1s]
      · simp

theorem genAmpDampChannel_params (γ s : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1).blochShift 2 = γ * (2 * s - 1) ∧
    (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1).effRate = γ ∧
    (0 < γ → (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1).effBias = s) := by
  have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ0
  have hsq1γ : Real.sqrt (1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have hsqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  have hsq1s : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have heff : (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1).effect0 =
      !![(1 - γ * (1 - s) : ℂ), 0; 0, (γ * s : ℂ)] := by
    unfold QubitChannel.effect0 QubitChannel.adjoint genAmpDampChannel
    dsimp only
    rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projBit, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, add_zero, zero_mul, Complex.sub_re,
          Complex.one_re]
        nlinarith [hsqγ, hsq1γ, hsqs, hsq1s]
      · simp
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, add_zero, zero_mul]
        nlinarith [hsqγ, hsq1γ, hsqs, hsq1s]
      · simp
  have htr : hermTrace (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1).effect0 =
      1 + γ * (2 * s - 1) := by
    rw [heff]; simp [hermTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
  have hbl : hermBloch (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1).effect0 = ![0, 0, 1 - γ] := by
    rw [heff]; ext k; fin_cases k <;> simp [hermBloch]; ring
  have hn : vecNorm3 (hermBloch (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1).effect0) = 1 - γ := by
    rw [hbl, vecNorm3, vecNormSq3]
    simp [Real.sqrt_sq (sub_nonneg.mpr hγ1)]
  have htz : (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1).blochShift 2 = γ * (2 * s - 1) := by
    have hp := ((channel_bloch_effect0_params (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1))).1
    linarith
  have hhi : (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1).eigHi = 1 - γ * (1 - s) := by
    unfold QubitChannel.eigHi hermEigHi; rw [htr, hn]; ring
  have hlo : (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1).eigLo = γ * s := by
    unfold QubitChannel.eigLo hermEigLo; rw [htr, hn]; ring
  have hrate : (genAmpDampChannel γ s hγ0 hγ1 hs0 hs1).effRate = γ := by
    unfold QubitChannel.effRate rate; rw [hhi, hlo]; ring
  refine ⟨htz, hrate, fun hpos => ?_⟩
  unfold QubitChannel.effBias bias
  rw [show rate _ _ = γ from hrate, hlo, mul_div_cancel_left₀ s hpos.ne']

/-- Unitary conjugation of a channel: `N_U(ρ) = U N(U† ρ U) U†`. -/
def conjugateChannel (U : Gate Qubit) (N : QubitChannel) : QubitChannel where
  krausNum := N.krausNum
  kraus := fun k => U.val * N.kraus k * star U.val
  tp := by
    have h : ∀ k, star (U.val * N.kraus k * star U.val) * (U.val * N.kraus k * star U.val) =
        U.val * (star (N.kraus k) * N.kraus k) * star U.val := by
      intro k
      simp only [Matrix.star_mul, star_star, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U.val) U.val, U.2.1, Matrix.one_mul]
    simp_rw [h]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, N.tp, Matrix.mul_one, U.2.2]

def rotYGate (θ : ℝ) : Gate Qubit :=
  let c : ℂ := (Real.cos (θ / 2) : ℂ)
  let s : ℂ := (Real.sin (θ / 2) : ℂ)
  ⟨!![c, -s; s, c], by
    have hcs : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (θ / 2)
    have hcsC : c * c + s * s = 1 := by
      dsimp only [c, s]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← sq, ← Complex.ofReal_add, hcs,
        Complex.ofReal_one]
    have hc : conj c = c := Complex.conj_ofReal _
    have hs : conj s = s := Complex.conj_ofReal _
    rw [unitary.mem_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.of_apply,
          RCLike.star_def, map_neg, hc, hs, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      · linear_combination hcsC
      · ring
      · ring
      · linear_combination hcsC
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.of_apply,
          RCLike.star_def, map_neg, hc, hs, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      · linear_combination hcsC
      · ring
      · ring
      · linear_combination hcsC⟩

/-- Zero-temperature amplitude damping tilted by angle `θ` from `Z` (SM Eq. S60). -/
def tiltedAmpDampChannel (γ θ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : QubitChannel :=
  conjugateChannel (rotYGate θ) (ampDampChannel γ h0 h1)

theorem tiltedAmpDampChannel_params (γ θ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (tiltedAmpDampChannel γ θ h0 h1).effRate =
      1 - Real.sqrt ((1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2) ∧
    (tiltedAmpDampChannel γ θ h0 h1).blochShift 2 = γ * Real.cos θ ∧
    γ / 2 ≤ (tiltedAmpDampChannel γ θ h0 h1).effRate ∧
    (tiltedAmpDampChannel γ θ h0 h1).effRate ≤ γ := by
  let N := tiltedAmpDampChannel γ θ h0 h1
  let c := Real.cos (θ / 2)
  let s := Real.sin (θ / 2)
  have hcos : Real.cos θ = c ^ 2 - s ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have h1' := Real.cos_sq_add_sin_sq (θ / 2)
    dsimp only [c, s]; linarith
  have hsin : Real.sin θ = 2 * s * c := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact h
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt h0
  have hsq1γ : Real.sqrt (1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have hU_eff : star (rotYGate θ).val * N.effect0 * (rotYGate θ).val =
      (ampDampChannel γ h0 h1).adjoint (star (rotYGate θ).val * projBit false * (rotYGate θ).val) := by
    unfold N tiltedAmpDampChannel conjugateChannel QubitChannel.effect0 QubitChannel.adjoint
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply sum_congr rfl; intro k _
    let U := rotYGate θ
    let K := (ampDampChannel γ h0 h1).kraus k
    change star U.val * (star (U.val * K * star U.val) * projBit false * (U.val * K * star U.val)) * U.val =
      star K * (star U.val * projBit false * U.val) * K
    simp only [StarMul.star_mul, star_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U.val) U.val, U.2.1, Matrix.one_mul, Matrix.mul_one]
  let Erot := (ampDampChannel γ h0 h1).adjoint
      (star (rotYGate θ).val * projBit false * (rotYGate θ).val)
  have hErot_entries :
      Erot = !![((c ^ 2 : ℝ) : ℂ), ((-(Real.sqrt (1 - γ) * s * c) : ℝ) : ℂ);
                ((-(Real.sqrt (1 - γ) * s * c) : ℝ) : ℂ),
                (((1 - γ) * s ^ 2 + γ * c ^ 2 : ℝ) : ℂ)] := by
    have hU : (rotYGate θ).val = !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)] := rfl
    unfold Erot QubitChannel.adjoint ampDampChannel
    dsimp only
    rw [Fin.sum_univ_two, hU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [projBit, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two];
       apply Complex.ext <;> simp [← Complex.ofReal_pow, ← Complex.ofReal_mul])
    · ring
    · ring
    · ring
    · have hid : Real.sqrt (1 - γ) * (s * s) * Real.sqrt (1 - γ) + Real.sqrt γ * (c * c) * Real.sqrt γ =
          Real.sqrt (1 - γ) ^ 2 * s ^ 2 + Real.sqrt γ ^ 2 * c ^ 2 := by ring
      rw [hid, hsq1γ, hsqγ]
  have hErot_herm : Erot.IsHermitian := by
    rw [hErot_entries]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have htr : hermTrace N.effect0 = hermTrace Erot := by
    have ht : Erot.trace = N.effect0.trace := by
      change ((ampDampChannel γ h0 h1).adjoint
        (star (rotYGate θ).val * projBit false * (rotYGate θ).val)).trace = N.effect0.trace
      rw [← hU_eff, Matrix.trace_mul_comm, ← Matrix.mul_assoc, (rotYGate θ).2.2, Matrix.one_mul]
    simp [hermTrace, ht]
  have htr_val : hermTrace N.effect0 = 1 + γ * Real.cos θ := by
    rw [htr, hErot_entries]
    simp only [hermTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.of_apply,
      Complex.add_re, Complex.ofReal_re]
    nlinarith [hcos, hcs]
  have hsq_eq : (N.effect0 * N.effect0).trace = (Erot * Erot).trace := by
    have hEeq : Erot = star (rotYGate θ).val * N.effect0 * (rotYGate θ).val := hU_eff.symm
    have hmul : Erot * Erot =
        star (rotYGate θ).val * (N.effect0 * N.effect0) * (rotYGate θ).val := by
      rw [hEeq]
      calc star (rotYGate θ).val * N.effect0 * (rotYGate θ).val *
              (star (rotYGate θ).val * N.effect0 * (rotYGate θ).val)
          = star (rotYGate θ).val * N.effect0 *
              ((rotYGate θ).val * star (rotYGate θ).val) * N.effect0 * (rotYGate θ).val := by
            simp only [Matrix.mul_assoc]
        _ = star (rotYGate θ).val * (N.effect0 * N.effect0) * (rotYGate θ).val := by
            rw [(rotYGate θ).2.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    conv_rhs => rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, (rotYGate θ).2.2, Matrix.one_mul]
  have htr2_id : ∀ A : Mat Qubit, A.IsHermitian →
      (A * A).trace.re = (hermTrace A ^ 2 + vecNormSq3 (hermBloch A)) / 2 := by
    intro A hA
    conv_lhs => rw [hermitian_eq_pauliCombo hA]
    simp only [pauliCombo, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    have htrP : ∀ a b : PLabel, (pauli a * pauli b).trace = if a = b then 2 else 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        (simp [pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
          Complex.I_mul_I]; try norm_num)
    simp only [htrP, ↓reduceIte, Fin.isValue]
    simp [vecNormSq3, Complex.add_re, Complex.mul_re]
    ring
  have hbl_sq : vecNormSq3 (hermBloch N.effect0) = vecNormSq3 (hermBloch Erot) := by
    have hre := congrArg Complex.re hsq_eq
    rw [htr2_id N.effect0 (channel_effect0_isEffect N).1.1, htr2_id Erot hErot_herm, htr] at hre
    linarith
  have hErot_bloch :
      vecNormSq3 (hermBloch Erot) =
        (1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2 := by
    rw [hErot_entries]
    simp only [vecNormSq3, hermBloch, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.of_apply, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, mul_zero, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [show (2 * -(Real.sqrt (1 - γ) * s * c)) ^ 2 =
      Real.sqrt (1 - γ) ^ 2 * (2 * s * c) ^ 2 by ring, hsq1γ, ← hsin]
    rw [show c ^ 2 - ((1 - γ) * s ^ 2 + γ * c ^ 2) = (1 - γ) * (c ^ 2 - s ^ 2) by ring,
      ← hcos]
    ring
  have hrate : N.effRate =
      1 - Real.sqrt ((1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2) := by
    have hp := ((channel_bloch_effect0_params N)).2.2.1
    rw [← ((channel_bloch_effect0_params N)).2.1] at hp
    rw [hp, vecNorm3, hbl_sq, hErot_bloch]
  have htz : N.blochShift 2 = γ * Real.cos θ := by
    have hp := ((channel_bloch_effect0_params N)).1
    linarith
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hlo_bnd : γ / 2 ≤ N.effRate := by
    rw [hrate]
    have hle : (1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2 ≤ (1 - γ / 2) ^ 2 := by
      have hnonneg1 : 0 ≤ (1 - γ) * γ * Real.cos θ ^ 2 :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) h0) (sq_nonneg _)
      have hnonneg2 : 0 ≤ γ ^ 2 / 4 := by positivity
      have hid : (1 - γ / 2) ^ 2 - ((1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2) =
          (1 - γ) * (1 - (Real.sin θ ^ 2 + Real.cos θ ^ 2)) +
          (1 - γ) * γ * Real.cos θ ^ 2 + γ ^ 2 / 4 := by ring
      rw [hsc, sub_self, mul_zero, zero_add] at hid
      linarith
    have hsq : Real.sqrt ((1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2) ≤ 1 - γ / 2 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - γ / 2)]
      exact Real.sqrt_le_sqrt hle
    linarith
  have hhi_bnd : N.effRate ≤ γ := by
    rw [hrate]
    have hge : (1 - γ) ^ 2 ≤ (1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2 := by
      have hnonneg : 0 ≤ (1 - γ) * γ * Real.sin θ ^ 2 :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) h0) (sq_nonneg _)
      have hid : ((1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2) - (1 - γ) ^ 2 =
          (1 - γ) ^ 2 * ((Real.sin θ ^ 2 + Real.cos θ ^ 2) - 1) +
          (1 - γ) * γ * Real.sin θ ^ 2 := by ring
      rw [hsc, sub_self, mul_zero, zero_add] at hid
      linarith
    have hsq : 1 - γ ≤ Real.sqrt ((1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - γ)]
      exact Real.sqrt_le_sqrt hge
    linarith
  exact ⟨hrate, htz, hlo_bnd, hhi_bnd⟩

/-- Pauli channel with probabilities `p : PLabel → ℝ` summing to `1` (SM Sec. VIII.B). -/
def pauliChannel (p : PLabel → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) : QubitChannel where
  krausNum := 4
  kraus := fun a => (Real.sqrt (p a) : ℂ) • pauli a
  tp := by
    have hterm : ∀ a : PLabel,
        star ((Real.sqrt (p a) : ℂ) • pauli a) * ((Real.sqrt (p a) : ℂ) • pauli a) =
          (p a : ℂ) • (1 : Mat Qubit) := by
      intro a
      rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli_star, pauli_sq]
      simp only [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
        ← Complex.ofReal_pow, Real.sq_sqrt (hp a)]
    simp_rw [hterm]
    rw [← Finset.sum_smul]
    have hsumC : (∑ a : PLabel, (p a : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
    rw [hsumC, one_smul]

theorem pauliChannel_params (p : PLabel → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    (pauliChannel p hp hsum).blochShift = 0 ∧
    (pauliChannel p hp hsum).effRate = 1 - |1 - 2 * (p 1 + p 2)| := by
  have hsum4 : p 0 + p 1 + p 2 + p 3 = 1 := by
    simpa [Fin.sum_univ_four] using hsum
  have hsq : ∀ a, Real.sqrt (p a) ^ 2 = p a := fun a => Real.sq_sqrt (hp a)
  have hunital : (pauliChannel p hp hsum).apply 1 = 1 := by
    unfold QubitChannel.apply pauliChannel
    have hterm : ∀ a : PLabel,
        ((Real.sqrt (p a) : ℂ) • pauli a) * 1 * star ((Real.sqrt (p a) : ℂ) • pauli a) =
          (p a : ℂ) • (1 : Mat Qubit) := by
      intro a
      rw [Matrix.mul_one, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        pauli_star, pauli_sq]
      simp only [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
        ← Complex.ofReal_pow, hsq a]
    simp_rw [hterm, ← Finset.sum_smul]
    have hsumC : (∑ a : PLabel, (p a : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
    rw [hsumC, one_smul]
  have hshift : (pauliChannel p hp hsum).blochShift = 0 := by
    ext j
    unfold QubitChannel.blochShift
    rw [hunital, Matrix.one_mul]
    fin_cases j <;> simp [pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have heff : (pauliChannel p hp hsum).effect0 =
      !![((p 0 + p 3 : ℝ) : ℂ), 0; 0, ((p 1 + p 2 : ℝ) : ℂ)] := by
    unfold QubitChannel.effect0 QubitChannel.adjoint pauliChannel
    dsimp only
    rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projBit, pauli, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        nlinarith [hsq 0, hsq 3]
      · simp
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
          Complex.neg_re, Complex.one_re, mul_neg, mul_one, neg_neg]
        nlinarith [hsq 1, hsq 2]
      · simp
  have hbl : hermBloch (pauliChannel p hp hsum).effect0 = ![0, 0, 1 - 2 * (p 1 + p 2)] := by
    rw [heff]
    ext k; fin_cases k <;> simp [hermBloch]
    linarith
  have hrate : (pauliChannel p hp hsum).effRate = 1 - |1 - 2 * (p 1 + p 2)| := by
    have hp' := ((channel_bloch_effect0_params (pauliChannel p hp hsum))).2.2.1
    rw [← ((channel_bloch_effect0_params (pauliChannel p hp hsum))).2.1] at hp'
    rw [hp', hbl, vecNorm3, vecNormSq3]
    simp [Real.sqrt_sq_eq_abs]
  exact ⟨hshift, hrate⟩

/-- Pure Z-dephasing channel: `M₀ = |0⟩⟨0|`, `γ_eff = 0` (SM Sec. VIII.B). -/
def dephasingChannel (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : QubitChannel :=
  pauliChannel ![1 - p, 0, 0, p]
    (fun a => by fin_cases a <;> simp <;> linarith)
    (by simp [Fin.sum_univ_four])

theorem dephasingChannel_params (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (dephasingChannel p h0 h1).effect0 = projBit false ∧
    (dephasingChannel p h0 h1).effect1 = projBit true ∧
    (dephasingChannel p h0 h1).effRate = 0 := by
  have hsq0 : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hsq3 : Real.sqrt p ^ 2 = p := Real.sq_sqrt h0
  have heff0 : (dephasingChannel p h0 h1).effect0 = projBit false := by
    unfold dephasingChannel QubitChannel.effect0 QubitChannel.adjoint pauliChannel
    dsimp only
    rw [Fin.sum_univ_four]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projBit, pauli, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.one_re]
      nlinarith [hsq0, hsq3]
    · simp
  have heff1 : (dephasingChannel p h0 h1).effect1 = projBit true := by
    have hadd := (channel_effect0_add_effect1 (dephasingChannel p h0 h1))
    rw [heff0] at hadd
    have hsub := projBit_add
    ext i j
    have h1' := congrArg (fun A : Mat Qubit => A i j) hadd
    have h2' := congrArg (fun A : Mat Qubit => A i j) hsub
    simp only [Matrix.add_apply] at h1' h2'
    exact add_left_cancel (h1'.trans h2'.symm)
  have hrate : (dephasingChannel p h0 h1).effRate = 0 := by
    have hp' := (pauliChannel_params ![1 - p, 0, 0, p]
      (fun a => by fin_cases a <;> simp <;> linarith)
      (by simp [Fin.sum_univ_four])).2
    change (pauliChannel ![1 - p, 0, 0, p] _ _).effRate = 0
    rw [hp']; simp
  exact ⟨heff0, heff1, hrate⟩

/-! ### 8. Multi-qubit product POVM, spectral reduction (SM Eq. S55), and perturbation bound -/

section MultiQubitPOVM

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Action of a product of single-qubit unitaries `V : I → Gate Qubit` on an `I`-qubit state. -/
def applyProdUnit (V : I → Gate Qubit) (ψ : (I → Bool) → ℂ) (z : I → Bool) : ℂ :=
  ∑ x : I → Bool, (∏ i : I, (V i).val (bitToQubit (z i)) (bitToQubit (x i))) * ψ x

/-- Product-unitary adjoint action on a state vector preserves total squared norm. -/
theorem applyProdUnit_norm_sq (V : I → Gate Qubit) (ψ : (I → Bool) → ℂ) :
    ∑ z : I → Bool, ‖applyProdUnit V ψ z‖ ^ 2 = ∑ x : I → Bool, ‖ψ x‖ ^ 2 := by
  have hcomplex :
      (∑ z : I → Bool, star (applyProdUnit V ψ z) * applyProdUnit V ψ z) =
        ∑ x : I → Bool, star (ψ x) * ψ x := by
    have hrew :
        (∑ z : I → Bool, star (applyProdUnit V ψ z) * applyProdUnit V ψ z) =
        ∑ x : I → Bool, ∑ x' : I → Bool,
          star (ψ x) * ψ x' *
            ∑ z : I → Bool, ∏ i : I,
              (star ((V i).val (bitToQubit (z i)) (bitToQubit (x i))) *
                (V i).val (bitToQubit (z i)) (bitToQubit (x' i))) := by
      simp only [applyProdUnit, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply sum_congr rfl; intro x' _
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro z _
      have hsp : star (∏ i : I, (V i).val (bitToQubit (z i)) (bitToQubit (x i))) =
          ∏ i : I, star ((V i).val (bitToQubit (z i)) (bitToQubit (x i))) :=
        map_prod (starRingEnd ℂ) _ _
      rw [hsp, Finset.prod_mul_distrib]
      ring
    rw [hrew]
    calc ∑ x : I → Bool, ∑ x' : I → Bool,
            star (ψ x) * ψ x' *
              ∑ z : I → Bool, ∏ i : I,
                (star ((V i).val (bitToQubit (z i)) (bitToQubit (x i))) *
                  (V i).val (bitToQubit (z i)) (bitToQubit (x' i)))
        = ∑ x : I → Bool, ∑ x' : I → Bool,
            star (ψ x) * ψ x' * (if x = x' then 1 else 0) := by
          apply sum_congr rfl; intro x _
          apply sum_congr rfl; intro x' _
          congr 1
          rw [← Fintype.prod_sum (f := fun i b =>
            star ((V i).val (bitToQubit b) (bitToQubit (x i))) *
              (V i).val (bitToQubit b) (bitToQubit (x' i)))]
          have hsite : ∀ i : I,
              (∑ b : Bool, star ((V i).val (bitToQubit b) (bitToQubit (x i))) *
                (V i).val (bitToQubit b) (bitToQubit (x' i))) =
              if x i = x' i then 1 else 0 := by
            intro i
            have hsum_q : (∑ b : Bool, star ((V i).val (bitToQubit b) (bitToQubit (x i))) *
                (V i).val (bitToQubit b) (bitToQubit (x' i))) =
                (star (V i).val * (V i).val) (bitToQubit (x i)) (bitToQubit (x' i)) := by
              rw [Matrix.mul_apply, ← bitQubitEquiv.sum_comp]
              apply sum_congr rfl; intro b _
              simp [bitQubitEquiv, Matrix.star_apply]
            rw [hsum_q, (V i).2.1, Matrix.one_apply]
            by_cases h : x i = x' i
            · simp [h]
            · have hne : bitToQubit (x i) ≠ bitToQubit (x' i) := fun he =>
                h (bitQubitEquiv.injective he)
              simp [h, hne]
          simp_rw [hsite]
          by_cases h : x = x'
          · subst h; simp
          · rw [if_neg h]
            have hex : ∃ i, x i ≠ x' i := Function.ne_iff.mp h
            obtain ⟨i, hi⟩ := hex
            exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
      _ = ∑ x : I → Bool, star (ψ x) * ψ x := by
          apply sum_congr rfl; intro x _
          simp
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.re_sum, RCLike.star_def, Complex.conj_mul',
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

/-- Born distribution of an `I`-qubit pure state `ψ`. -/
def bornProb (ψ : (I → Bool) → ℂ) (x : I → Bool) : ℝ := ‖ψ x‖ ^ 2

/-- Output probability of measuring a product binary POVM `{E i false, E i true}` on state `ψ`. -/
def povmProb (ψ : (I → Bool) → ℂ) (E : I → Bool → Mat Qubit) (y : I → Bool) : ℝ :=
  (∑ x : I → Bool, ∑ x' : I → Bool,
    star (ψ x) * (∏ i : I, E i (y i) (bitToQubit (x i)) (bitToQubit (x' i))) * ψ x').re

/-- Binary effect pair associated to a single-qubit effect `M₀` (`false ↦ M₀`, `true ↦ I - M₀`). -/
def binaryPOVM (M₀ : I → Mat Qubit) (i : I) (b : Bool) : Mat Qubit :=
  if b then 1 - M₀ i else M₀ i

theorem povmProb_diag_form (ψ : (I → Bool) → ℂ) (M₀ : I → Mat Qubit)
    (hH : ∀ i, (M₀ i).IsHermitian) (y : I → Bool) :
    povmProb ψ (binaryPOVM M₀) y =
      ∑ z : I → Bool, bornProb (applyProdUnit (fun i => hermDiagGate (M₀ i)) ψ) z *
        ∏ i : I, readout (hermEigHi (M₀ i)) (hermEigLo (M₀ i)) (z i) (y i) := by
  let V : I → Gate Qubit := fun i => hermDiagGate (M₀ i)
  have hE : ∀ i (b : Bool) (p q : Qubit),
      binaryPOVM M₀ i b p q =
        ∑ r : Bool, star ((V i).val (bitToQubit r) p) *
          (readout (hermEigHi (M₀ i)) (hermEigLo (M₀ i)) r b : ℂ) *
          (V i).val (bitToQubit r) q := by
    intro i b p q
    have hmat : binaryPOVM M₀ i b =
        star (V i).val *
          diag2 (readout (hermEigHi (M₀ i)) (hermEigLo (M₀ i)) false b)
                (readout (hermEigHi (M₀ i)) (hermEigLo (M₀ i)) true b) * (V i).val := by
      cases b
      · simp only [binaryPOVM, Bool.false_eq_true, ↓reduceIte, readout, bit]
        exact hermDiagGate_reconstruct (hH i)
      · simp only [binaryPOVM, ↓reduceIte, readout, bit]
        conv_lhs => rw [hermDiagGate_reconstruct (hH i)]
        have hid : (1 : Mat Qubit) = star (V i).val * (1 : Mat Qubit) * (V i).val := by
          rw [Matrix.mul_one, (V i).2.1]
        conv_lhs => arg 1; rw [hid]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2
        ext r s; fin_cases r <;> fin_cases s <;> simp [diag2]
    rw [hmat, Matrix.mul_apply]
    have hdiag_mul : ∀ s : Qubit,
        (star (V i).val *
          diag2 (readout (hermEigHi (M₀ i)) (hermEigLo (M₀ i)) false b)
                (readout (hermEigHi (M₀ i)) (hermEigLo (M₀ i)) true b)) p s =
        star ((V i).val s p) *
          (readout (hermEigHi (M₀ i)) (hermEigLo (M₀ i)) (qubitToBit s) b : ℂ) := by
      intro s
      rw [Matrix.mul_apply]
      fin_cases s <;>
        simp [diag2, qubitToBit, Matrix.star_apply, Fin.sum_univ_two]
    simp_rw [hdiag_mul]
    rw [← bitQubitEquiv.sum_comp]
    apply sum_congr rfl; intro r _
    simp [bitQubitEquiv, qubitToBit_bitToQubit]
  have hcomplex :
      (∑ x : I → Bool, ∑ x' : I → Bool,
        star (ψ x) *
          (∏ i : I, binaryPOVM M₀ i (y i) (bitToQubit (x i)) (bitToQubit (x' i))) * ψ x') =
      ∑ z : I → Bool,
        (star (applyProdUnit V ψ z) * applyProdUnit V ψ z) *
          ((∏ i : I, readout (hermEigHi (M₀ i)) (hermEigLo (M₀ i)) (z i) (y i) : ℝ) : ℂ) := by
    have hlhs : ∀ x x' : I → Bool,
        (∏ i : I, binaryPOVM M₀ i (y i) (bitToQubit (x i)) (bitToQubit (x' i))) =
        ∑ z : I → Bool,
          (∏ i : I, star ((V i).val (bitToQubit (z i)) (bitToQubit (x i)))) *
          (∏ i : I, (V i).val (bitToQubit (z i)) (bitToQubit (x' i))) *
          ((∏ i : I, readout (hermEigHi (M₀ i)) (hermEigLo (M₀ i)) (z i) (y i) : ℝ) : ℂ) := by
      intro x x'
      simp_rw [hE]
      rw [Fintype.prod_sum]
      apply sum_congr rfl; intro z _
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply prod_congr rfl; intro i _; ring
    simp_rw [hlhs, Finset.mul_sum, Finset.sum_mul]
    conv_rhs =>
      arg 2; ext z
      simp only [applyProdUnit, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext x'
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro x' _
    apply sum_congr rfl; intro z _
    have hsp : star (∏ i : I, (V i).val (bitToQubit (z i)) (bitToQubit (x i))) =
        ∏ i : I, star ((V i).val (bitToQubit (z i)) (bitToQubit (x i))) :=
      map_prod (starRingEnd ℂ) _ _
    rw [hsp]
    ring
  unfold povmProb bornProb
  rw [hcomplex, Complex.re_sum]
  apply sum_congr rfl; intro z _
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- SM Eq. (S55): exact spectral reduction of a product single-qubit channel readout
to a random erasure mask + retained Born marginal of `V^{⊗n} ψ` + biased fill bits. -/
theorem povmProb_eq_mask_expansion (ψ : (I → Bool) → ℂ) (N : QubitChannel) (y : I → Bool) :
    povmProb ψ (binaryPOVM (fun _ => N.effect0)) y =
      ∑ S ∈ (univ : Finset I).powerset,
        maskWeight N.effRate S *
        retained (bornProb (applyProdUnit (fun _ => N.diagGate) ψ)) S y *
        ∏ i ∈ S, bit N.effBias (y i) := by
  rw [povmProb_diag_form ψ (fun _ => N.effect0) (fun _ => (channel_effect0_isEffect N).1.1) y]
  have hb := (channel_eig_bounds N)
  exact mask_expansion hb.1 hb.2.1 hb.2.2
    (bornProb (applyProdUnit (fun _ => N.diagGate) ψ)) y

/-- Single-site POVM operator-norm perturbation: changing the binary effect at a single site `k`
by operator norm `≤ ν` changes the joint output distribution by TV at most `ν` (SM Sec. VIII.A). -/
theorem tv_povmProb_single_site (ψ : (I → Bool) → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (M M' : I → Mat Qubit) (k : I)
    (hM : ∀ i, IsEffect (M i)) (hM' : IsEffect (M' k))
    (heq : ∀ i, i ≠ k → M i = M' i) :
    tv (povmProb ψ (binaryPOVM M)) (povmProb ψ (binaryPOVM M')) ≤
      hermOpNorm (M k - M' k) := by
  -- Rotate all sites `i ≠ k` into the eigenbasis of `M i`, leaving site `k` untouched.
  let V : I → Gate Qubit := fun i => if i = k then 1 else hermDiagGate (M i)
  let φ : (I → Bool) → ℂ := applyProdUnit V ψ
  have hφ_norm : ∑ z, ‖φ z‖ ^ 2 = 1 := by
    rw [applyProdUnit_norm_sq, hψ]
  let c : ∀ i, Bool → Bool → ℝ := fun i r b =>
    readout (hermEigHi (M i)) (hermEigLo (M i)) r b
  have hc_nonneg : ∀ i r b, 0 ≤ c i r b := by
    intro i r b
    have hb := (isEffect_iff_eigs (hM i).1.1).mp (hM i)
    have hle := hermEigLo_le_hi (M i)
    cases r <;> cases b <;> simp [c, readout, bit] <;> linarith
  have hc_sum : ∀ i r, c i r false + c i r true = 1 := by
    intro i r; cases r <;> simp [c, readout, bit]
  let D : Mat Qubit := M k - M' k
  have hD_herm : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, (hM k).1.1, hM'.1.1]
  -- Evaluate the difference at any outcome `y` with `y k = false` in terms of `φ` and `D`.
  have hdiff_eval : ∀ (E : Mat Qubit) (y : I → Bool),
      let F : I → Bool → Mat Qubit := fun i b =>
        if i = k then (if b then 1 - E else E) else binaryPOVM M i b
      (∑ x : I → Bool, ∑ x' : I → Bool,
        star (ψ x) * (∏ i : I, F i (y i) (bitToQubit (x i)) (bitToQubit (x' i))) * ψ x') =
      ∑ z : {j : I // j ≠ k} → Bool,
        ((∏ j : {j : I // j ≠ k}, c j.1 (z j) (y j.1) : ℝ) : ℂ) *
        quadForm (if y k then 1 - E else E)
          (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩)) := by
    intro E y F
    -- Expand `F i (y i)` via `V i` at every site `i ≠ k`, and trivially via `V k = 1` at `i = k`.
    have hF_ne : ∀ (i : I) (hi : i ≠ k) (p q : Qubit),
        F i (y i) p q =
          ∑ r : Bool, star ((V i).val (bitToQubit r) p) * (c i r (y i) : ℂ) *
            (V i).val (bitToQubit r) q := by
      intro i hi p q
      simp only [F, V, if_neg hi]
      have hmat : binaryPOVM M i (y i) =
          star (hermDiagGate (M i)).val *
            diag2 (c i false (y i)) (c i true (y i)) * (hermDiagGate (M i)).val := by
        cases hy : y i
        · simp only [binaryPOVM, Bool.false_eq_true, ↓reduceIte, c, readout, bit]
          exact hermDiagGate_reconstruct (hM i).1.1
        · simp only [binaryPOVM, ↓reduceIte, c, readout, bit]
          conv_lhs => rw [hermDiagGate_reconstruct (hM i).1.1]
          have hid : (1 : Mat Qubit) =
              star (hermDiagGate (M i)).val * (1 : Mat Qubit) * (hermDiagGate (M i)).val := by
            rw [Matrix.mul_one, (hermDiagGate (M i)).2.1]
          conv_lhs => arg 1; rw [hid]
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2
          ext r s; fin_cases r <;> fin_cases s <;> simp [diag2]
      rw [hmat, Matrix.mul_apply]
      have hdm : ∀ s : Qubit,
          (star (hermDiagGate (M i)).val * diag2 (c i false (y i)) (c i true (y i))) p s =
          star ((hermDiagGate (M i)).val s p) * (c i (qubitToBit s) (y i) : ℂ) := by
        intro s; rw [Matrix.mul_apply]
        fin_cases s <;> simp [diag2, qubitToBit, Matrix.star_apply, Fin.sum_univ_two]
      simp_rw [hdm]
      rw [← bitQubitEquiv.sum_comp]
      apply sum_congr rfl; intro r _
      simp [bitQubitEquiv, qubitToBit_bitToQubit]
    have hprod : ∀ x x' : I → Bool,
        (∏ i : I, F i (y i) (bitToQubit (x i)) (bitToQubit (x' i))) =
        (if y k then 1 - E else E) (bitToQubit (x k)) (bitToQubit (x' k)) *
        ∑ z : {j : I // j ≠ k} → Bool,
          ((∏ j : {j : I // j ≠ k}, c j.1 (z j) (y j.1) : ℝ) : ℂ) *
          (∏ j : {j : I // j ≠ k},
            star ((V j.1).val (bitToQubit (z j)) (bitToQubit (x j.1)))) *
          (∏ j : {j : I // j ≠ k},
            (V j.1).val (bitToQubit (z j)) (bitToQubit (x' j.1))) := by
      intro x x'
      rw [← Finset.mul_prod_erase univ _ (mem_univ k)]
      have hFk : F k (y k) (bitToQubit (x k)) (bitToQubit (x' k)) =
          (if y k then 1 - E else E) (bitToQubit (x k)) (bitToQubit (x' k)) := by
        simp [F]
      rw [hFk]
      congr 1
      have herase :
          (∏ i ∈ univ.erase k, F i (y i) (bitToQubit (x i)) (bitToQubit (x' i))) =
          ∏ j : {j : I // j ≠ k}, F j.1 (y j.1) (bitToQubit (x j.1)) (bitToQubit (x' j.1)) := by
        exact (Finset.prod_subtype (univ.erase k) (p := fun j => j ≠ k) (fun j => by simp)
          (fun i => F i (y i) (bitToQubit (x i)) (bitToQubit (x' i)))).symm |> fun h => h.symm
      rw [herase]
      have hsub : ∀ j : {j : I // j ≠ k},
          F j.1 (y j.1) (bitToQubit (x j.1)) (bitToQubit (x' j.1)) =
            ∑ r : Bool, star ((V j.1).val (bitToQubit r) (bitToQubit (x j.1))) *
              (c j.1 r (y j.1) : ℂ) * (V j.1).val (bitToQubit r) (bitToQubit (x' j.1)) :=
        fun j => hF_ne j.1 j.2 _ _
      simp_rw [hsub]
      rw [Fintype.prod_sum]
      apply sum_congr rfl; intro z _
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply prod_congr rfl; intro j _; ring
    have hphi_split : ∀ (z : {j : I // j ≠ k} → Bool) (q : Qubit),
        φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩) =
        ∑ x : I → Bool,
          (if bitToQubit (x k) = q then 1 else 0) *
          (∏ j : {j : I // j ≠ k},
            (V j.1).val (bitToQubit (z j)) (bitToQubit (x j.1))) * ψ x := by
      intro z q
      unfold φ applyProdUnit
      apply sum_congr rfl; intro x _
      rw [← Finset.mul_prod_erase univ _ (mem_univ k)]
      have hVk : (V k).val (bitToQubit (if hk : k = k then qubitToBit q else z ⟨k, hk⟩))
          (bitToQubit (x k)) = if bitToQubit (x k) = q then 1 else 0 := by
        simp only [V, ↓reduceDIte, ↓reduceIte, bitToQubit_qubitToBit]
        change (1 : Mat Qubit) q (bitToQubit (x k)) = _
        rw [Matrix.one_apply]
        by_cases h : q = bitToQubit (x k)
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hVk]
      have herase :
          (∏ i ∈ univ.erase k,
            (V i).val (bitToQubit (if hi : i = k then qubitToBit q else z ⟨i, hi⟩))
              (bitToQubit (x i))) =
          ∏ j : {j : I // j ≠ k}, (V j.1).val (bitToQubit (z j)) (bitToQubit (x j.1)) := by
        have h1 :
            (∏ i ∈ univ.erase k,
              (V i).val (bitToQubit (if hi : i = k then qubitToBit q else z ⟨i, hi⟩))
                (bitToQubit (x i))) =
            ∏ j : {j : I // j ≠ k},
              (V j.1).val (bitToQubit (if hi : j.1 = k then qubitToBit q else z ⟨j.1, hi⟩))
                (bitToQubit (x j.1)) :=
          Finset.prod_subtype (univ.erase k) (p := fun j => j ≠ k) (fun j => by simp)
            (fun i => (V i).val (bitToQubit (if hi : i = k then qubitToBit q else z ⟨i, hi⟩))
              (bitToQubit (x i)))
        rw [h1]
        apply prod_congr rfl; intro j _
        rw [dif_neg j.2]
      rw [herase]
    -- Expand RHS `quadForm` into sums over `x, x'`.
    have hrhs_term : ∀ z : {j : I // j ≠ k} → Bool,
        quadForm (if y k then 1 - E else E)
          (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩)) =
        ∑ x : I → Bool, ∑ x' : I → Bool,
          star (ψ x) *
            ((if y k then 1 - E else E) (bitToQubit (x k)) (bitToQubit (x' k)) *
            (∏ j : {j : I // j ≠ k},
              star ((V j.1).val (bitToQubit (z j)) (bitToQubit (x j.1)))) *
            (∏ j : {j : I // j ≠ k},
              (V j.1).val (bitToQubit (z j)) (bitToQubit (x' j.1)))) * ψ x' := by
      intro z
      unfold quadForm Matrix.mulVec dotProduct
      simp only [Pi.star_apply]
      have hphi_star : ∀ q : Qubit,
          star (φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩)) =
          ∑ x : I → Bool,
            star (ψ x) *
              (∏ j : {j : I // j ≠ k},
                star ((V j.1).val (bitToQubit (z j)) (bitToQubit (x j.1)))) *
              star (if bitToQubit (x k) = q then (1 : ℂ) else 0) := by
        intro q
        rw [hphi_split, star_sum]
        apply sum_congr rfl; intro x _
        rw [star_mul', star_mul',
          show star (∏ j : {j : I // j ≠ k}, (V j.1).val (bitToQubit (z j)) (bitToQubit (x j.1))) =
            ∏ j : {j : I // j ≠ k}, star ((V j.1).val (bitToQubit (z j)) (bitToQubit (x j.1))) from
            map_prod (starRingEnd ℂ) _ _]
        ring
      simp_rw [hphi_star]
      simp_rw [hphi_split]
      simp only [Finset.mul_sum, Finset.sum_mul]
      -- Swap sums to outer `x`, middle `x'`, inner `q, q'`.
      have hq_collapse : ∀ x x' : I → Bool,
          (∑ q : Qubit, ∑ q' : Qubit,
            star (ψ x) *
              (∏ j : {j : I // j ≠ k}, star ((V j.1).val (bitToQubit (z j)) (bitToQubit (x j.1)))) *
              star (if bitToQubit (x k) = q then (1 : ℂ) else 0) *
              ((if y k then 1 - E else E) q q' *
                ((if bitToQubit (x' k) = q' then (1 : ℂ) else 0) *
                (∏ j : {j : I // j ≠ k}, (V j.1).val (bitToQubit (z j)) (bitToQubit (x' j.1))) *
                ψ x'))) =
          star (ψ x) *
            ((if y k then 1 - E else E) (bitToQubit (x k)) (bitToQubit (x' k)) *
            (∏ j : {j : I // j ≠ k},
              star ((V j.1).val (bitToQubit (z j)) (bitToQubit (x j.1)))) *
            (∏ j : {j : I // j ≠ k},
              (V j.1).val (bitToQubit (z j)) (bitToQubit (x' j.1)))) * ψ x' := by
        intro x x'
        rw [Finset.sum_eq_single (bitToQubit (x k))]
        · rw [Finset.sum_eq_single (bitToQubit (x' k))]
          · simp; ring
          · intro q' _ hq'; simp [hq'.symm]
          · intro h; exact absurd (mem_univ _) h
        · intro q _ hq
          apply Finset.sum_eq_zero; intro q' _
          simp [hq.symm]
        · intro h; exact absurd (mem_univ _) h
      simp_rw [← hq_collapse]
      let G : (I → Bool) → (I → Bool) → Qubit → Qubit → ℂ := fun x x' q q' =>
        star (ψ x) *
          (∏ j : {j : I // j ≠ k}, star ((V j.1).val (bitToQubit (z j)) (bitToQubit (x j.1)))) *
          star (if bitToQubit (x k) = q then (1 : ℂ) else 0) *
          ((if y k then 1 - E else E) q q' *
            ((if bitToQubit (x' k) = q' then (1 : ℂ) else 0) *
            (∏ j : {j : I // j ≠ k}, (V j.1).val (bitToQubit (z j)) (bitToQubit (x' j.1))) *
            ψ x'))
      have hswap : ∀ (F4 : (I → Bool) → (I → Bool) → Qubit → Qubit → ℂ),
          (∑ q : Qubit, ∑ q' : Qubit, ∑ x' : I → Bool, ∑ x : I → Bool, F4 x x' q q') =
          (∑ x : I → Bool, ∑ x' : I → Bool, ∑ q : Qubit, ∑ q' : Qubit, F4 x x' q q') := by
        intro F4
        calc (∑ q, ∑ q', ∑ x', ∑ x, F4 x x' q q')
            = ∑ q, ∑ q', ∑ x, ∑ x', F4 x x' q q' := by
              congr 1; ext q; congr 1; ext q'; exact Finset.sum_comm
          _ = ∑ q, ∑ x, ∑ q', ∑ x', F4 x x' q q' := by
              congr 1; ext q; exact Finset.sum_comm
          _ = ∑ q, ∑ x, ∑ x', ∑ q', F4 x x' q q' := by
              congr 1; ext q; congr 1; ext x; exact Finset.sum_comm
          _ = ∑ x, ∑ q, ∑ x', ∑ q', F4 x x' q q' := Finset.sum_comm
          _ = ∑ x, ∑ x', ∑ q, ∑ q', F4 x x' q q' := by
              congr 1; ext x; exact Finset.sum_comm
      exact hswap G
    simp_rw [hprod, hrhs_term, Finset.mul_sum, Finset.sum_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext x
      rw [Finset.sum_comm]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro x' _
    apply sum_congr rfl; intro z _
    ring
  -- Now compare `povmProb ψ (binaryPOVM M) y` and `povmProb ψ (binaryPOVM M') y`.
  have hdiff_y : ∀ y : I → Bool,
      |povmProb ψ (binaryPOVM M) y - povmProb ψ (binaryPOVM M') y| ≤
      ∑ z : {j : I // j ≠ k} → Bool,
        (∏ j : {j : I // j ≠ k}, c j.1 (z j) (y j.1)) *
        hermOpNorm D *
        vecNormSq2 (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩)) := by
    intro y
    have hM_eq : povmProb ψ (binaryPOVM M) y =
        (∑ z : {j : I // j ≠ k} → Bool,
          ((∏ j : {j : I // j ≠ k}, c j.1 (z j) (y j.1) : ℝ) : ℂ) *
          quadForm (if y k then 1 - M k else M k)
            (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩))).re := by
      unfold povmProb
      congr 1
      have h1 := hdiff_eval (M k) y
      refine Eq.trans ?_ h1
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro x' _
      congr 2
      apply prod_congr rfl; intro i _
      by_cases hi : i = k
      · subst hi; simp [binaryPOVM]
      · simp [hi]
    have hM'_eq : povmProb ψ (binaryPOVM M') y =
        (∑ z : {j : I // j ≠ k} → Bool,
          ((∏ j : {j : I // j ≠ k}, c j.1 (z j) (y j.1) : ℝ) : ℂ) *
          quadForm (if y k then 1 - M' k else M' k)
            (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩))).re := by
      unfold povmProb
      congr 1
      have h1 := hdiff_eval (M' k) y
      refine Eq.trans ?_ h1
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro x' _
      congr 2
      apply prod_congr rfl; intro i _
      by_cases hi : i = k
      · subst hi; simp [binaryPOVM]
      · simp [hi, binaryPOVM, heq i hi]
    rw [hM_eq, hM'_eq, ← Complex.sub_re, ← Finset.sum_sub_distrib, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum; intro z _
    rw [← mul_sub]
    have hq_sub : ∀ v : Qubit → ℂ,
        quadForm (if y k then 1 - M k else M k) v -
        quadForm (if y k then 1 - M' k else M' k) v =
        (if y k then -quadForm D v else quadForm D v) := by
      intro v
      cases y k
      · simp only [Bool.false_eq_true, ↓reduceIte, D, quadForm, Matrix.sub_mulVec, dotProduct_sub]
      · simp only [↓reduceIte, D, quadForm, Matrix.sub_mulVec, dotProduct_sub]
        ring
    rw [hq_sub]
    have hre_mul :
        (((∏ j : {j : I // j ≠ k}, c j.1 (z j) (y j.1) : ℝ) : ℂ) *
          (if y k then -quadForm D
            (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩))
          else quadForm D
            (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩)))).re =
        (∏ j : {j : I // j ≠ k}, c j.1 (z j) (y j.1)) *
          (if y k then -(quadForm D
            (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩))).re
          else (quadForm D
            (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩))).re) := by
      cases y k <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.neg_re, Complex.neg_im, mul_zero, zero_mul, sub_zero,
          mul_neg]
    rw [hre_mul, abs_mul]
    have hc_prod_nn : 0 ≤ ∏ j : {j : I // j ≠ k}, c j.1 (z j) (y j.1) :=
      Finset.prod_nonneg fun j _ => hc_nonneg j.1 (z j) (y j.1)
    rw [abs_of_nonneg hc_prod_nn]
    have habs_yk : ∀ r : ℝ, |(if y k then -r else r)| = |r| := fun r => by cases y k <;> simp
    rw [habs_yk, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hermOpNorm_quadForm_le hD_herm _) hc_prod_nn
  -- Sum over all outcomes `y : I → Bool` using `(y k, y|_{≠k})`.
  unfold tv
  have hsum_le :
      (∑ y : I → Bool, |povmProb ψ (binaryPOVM M) y - povmProb ψ (binaryPOVM M') y|) ≤
      2 * hermOpNorm D := by
    refine (sum_le_sum fun y _ => hdiff_y y).trans ?_
    -- Split `y : I → Bool` into `b = y k` and `y' : {j // j ≠ k} → Bool`.
    let eY : (Bool × ({j : I // j ≠ k} → Bool)) ≃ (I → Bool) :=
      { toFun := fun p i => if hi : i = k then p.1 else p.2 ⟨i, hi⟩
        invFun := fun y => (y k, fun j => y j.1)
        left_inv := fun ⟨b, y'⟩ => by
          ext
          · simp
          · rename_i j; simp [dif_neg j.2]
        right_inv := fun y => by
          ext i; by_cases hi : i = k <;> simp [hi] }
    rw [← eY.sum_comp, Fintype.sum_prod_type]
    have hconst_b : ∀ (b : Bool) (y' : {j : I // j ≠ k} → Bool) (z : {j : I // j ≠ k} → Bool),
        (∏ j : {j : I // j ≠ k}, c j.1 (z j) (eY (b, y') j.1)) =
        ∏ j : {j : I // j ≠ k}, c j.1 (z j) (y' j) := by
      intro b y' z
      apply prod_congr rfl; intro j _
      simp [eY, dif_neg j.2]
    simp_rw [hconst_b, Fintype.sum_bool]
    rw [← two_mul]
    rw [Finset.sum_comm]
    have hsum_y' : ∀ z : {j : I // j ≠ k} → Bool,
        (∑ y' : {j : I // j ≠ k} → Bool,
          (∏ j : {j : I // j ≠ k}, c j.1 (z j) (y' j)) * hermOpNorm D *
            vecNormSq2 (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩))) =
        hermOpNorm D *
          vecNormSq2 (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩)) := by
      intro z
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Fintype.prod_sum]
      have h1 : ∀ j : {j : I // j ≠ k}, (∑ b : Bool, c j.1 (z j) b) = 1 := by
        intro j; rw [Fintype.sum_bool, add_comm]; exact hc_sum j.1 (z j)
      simp_rw [h1, Finset.prod_const_one, one_mul]
    simp_rw [hsum_y', ← Finset.mul_sum]
    have hsum_z :
        (∑ z : {j : I // j ≠ k} → Bool,
          vecNormSq2 (fun q => φ (fun i => if hi : i = k then qubitToBit q else z ⟨i, hi⟩))) = 1 := by
      rw [← hφ_norm, ← eY.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      apply sum_congr rfl; intro z _
      unfold vecNormSq2
      rw [Fintype.sum_bool, add_comm]
      simp only [eY, qubitToBit, beq_iff_eq, Fin.zero_ne_one, ↓reduceIte]
      rfl
    rw [hsum_z, mul_one]
  linarith

/-- `n`-qubit POVM operator-norm perturbation bound (SM Sec. VIII.A):
replacing a product binary POVM `{M₀, I - M₀}^{⊗n}` by `{M1, I - M1}^{⊗n}`
changes the joint output distribution by TV at most `n · ‖M₀ - M1‖_op`. -/
theorem tv_povmProb_le {n : ℕ} (ψ : (Fin n → Bool) → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (M₀ M1 : Mat Qubit) (hM₀ : IsEffect M₀) (hM1 : IsEffect M1) :
    tv (povmProb ψ (binaryPOVM (fun _ => M₀)))
       (povmProb ψ (binaryPOVM (fun _ => M1))) ≤
      (n : ℝ) * hermOpNorm (M₀ - M1) := by
  let H : ℕ → Fin n → Mat Qubit := fun t i => if i.1 < t then M1 else M₀
  let P : ℕ → (Fin n → Bool) → ℝ := fun t => povmProb ψ (binaryPOVM (H t))
  have hP0 : P 0 = povmProb ψ (binaryPOVM (fun _ => M₀)) := by
    ext y; simp [P, H]
  have hPn : P n = povmProb ψ (binaryPOVM (fun _ => M1)) := by
    ext y; simp [P, H, Fin.is_lt]
  rw [← hP0, ← hPn]
  have hstep : ∀ t < n, tv (P t) (P (t + 1)) ≤ (2 * hermOpNorm (M₀ - M1)) / 2 := by
    intro t ht
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    let k : Fin n := ⟨t, ht⟩
    have hH_eff : ∀ i, IsEffect (H t i) := fun i => by
      dsimp only [H]; split_ifs <;> assumption
    have hHk' : IsEffect (H (t + 1) k) := by
      simp [H, k, hM1]
    have hHeq : ∀ i, i ≠ k → H t i = H (t + 1) i := by
      intro i hi
      have hne : i.1 ≠ t := fun he => hi (Fin.ext he)
      dsimp only [H]
      have hiff : i.1 < t ↔ i.1 < t + 1 := by omega
      simp [hiff]
    have hbound := tv_povmProb_single_site ψ hψ (H t) (H (t + 1)) k hH_eff hHk' hHeq
    have hHk_diff : H t k - H (t + 1) k = M₀ - M1 := by
      simp [H, k]
    rwa [hHk_diff] at hbound
  have hhyb := tv_hybrid P (fun _ => 2 * hermOpNorm (M₀ - M1)) n hstep
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hhyb
  linarith

end MultiQubitPOVM

end
end FinalLayer.Repaired
