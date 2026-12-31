import Mathlib.LinearAlgebra.Matrix.Spectrum
import Paper.Seeded.Circuit
import Paper.Seeded.Sampler
import FinalLayer.Channels

/-!
# Concrete Qubit CPTP Channels, Spectral Reduction (Theorem 2), and SM Section VII

This module formalizes Theorem 2 (`thm:channel`) and all of Supplemental Material
Section VII directly on concrete `2 × 2` complex Kraus CPTP channels and concrete
`2^n`-dimensional entangled quantum states:

1. Concrete Kraus CPTP channels `QubitChannel`, adjoint `adjointChannel`, concrete
   effects `effect0 = N†(|0⟩⟨0|)` and `effect1 = N†(|1⟩⟨1|) = I - effect0`,
   proved Hermitian with `0 ≤ effect0 ≤ I`.
2. Concrete `2 × 2` spectral decomposition of `effect0` via Mathlib's
   `Matrix.IsHermitian.spectral_theorem`, yielding an explicit unitary `V ∈ U(2)`
   and eigenvalues `0 ≤ λ_- ≤ λ_+ ≤ 1`, concrete Eq. (9) effect decomposition,
   and concrete **Nonunital Positivity** (`N(I) ≠ I → 0 < γ_eff`).
3. Concrete `n`-qubit entangled noisy Born probability `noisyBorn N ψ x` and the
   exact tensor-product mask mixture identity (SM Eq. S53 / `sm:fill`).
4. Concrete reduction of Theorem 2 to Theorem 1 (`noisyCircuit_tv_reduction`) by
   absorbing `V^{⊗n}` into the last touching `U(4)` Haar gates via
   `circuitState_absorb_singles` and left-invariance of `circuitHaar`.
5. Concrete Bloch representation (`u ↦ A u + t`, SM Eq. S54–S56):
   `γ_eff = 1 - ‖a‖₂`, `‖A u‖₂² + ‖t‖₂² ≤ 1`, `γ_eff ≥ 1 - √(1 - ‖t‖₂²)`,
   all six concrete channels of Table I (depolarization, amplitude damping,
   generalized amplitude damping, Pauli noise, `Z`-dephasing, unitary rotation),
   and tilted amplitude damping `γ/2 ≤ γ_eff ≤ γ` (Eq. S56).
6. Concrete Weyl eigenvalue perturbation (`|γ̃_eff - γ_eff| ≤ 2ν`) and `n`-qubit
   effect perturbation bound (`TV ≤ n ν`, SM line 559).
-/

set_option autoImplicit false
namespace Paper.Seeded.ChannelsConcrete
open Finset Matrix MeasureTheory Real FinalLayer Paper.HaarMeasure Paper.Seeded.Circuit Paper.Seeded.Sampler
open scoped ComplexConjugate
noncomputable section

/-! ## 1. Concrete Kraus CPTP Qubit Channels and Effects `M_0, M_1` -/

/-- A concrete single-qubit CPTP channel specified by a finite set of `2 × 2` Kraus operators. -/
structure QubitChannel where
  k : ℕ
  kraus : Fin k → Mat Qubit
  tp : ∑ a : Fin k, star (kraus a) * kraus a = 1

/-- Schrödinger-picture channel action `N(ρ) = ∑_a K_a ρ K_a†`. -/
def applyChannel (N : QubitChannel) (ρ : Mat Qubit) : Mat Qubit :=
  ∑ a : Fin N.k, N.kraus a * ρ * star (N.kraus a)

/-- Heisenberg-picture adjoint `N†(M) = ∑_a K_a† M K_a`. -/
def adjointChannel (N : QubitChannel) (M : Mat Qubit) : Mat Qubit :=
  ∑ a : Fin N.k, star (N.kraus a) * M * N.kraus a

/-- Computational-basis projectors `|0⟩⟨0|` and `|1⟩⟨1|`. -/
def proj0 : Mat Qubit := Matrix.of ![![1, 0], ![0, 0]]
def proj1 : Mat Qubit := Matrix.of ![![0, 0], ![0, 1]]

theorem proj0_add_proj1 : proj0 + proj1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, proj1]

/-- Concrete readout POVM effects `M_0 = N†(|0⟩⟨0|)` and `M_1 = N†(|1⟩⟨1|)`. -/
def effect0 (N : QubitChannel) : Mat Qubit := adjointChannel N proj0
def effect1 (N : QubitChannel) : Mat Qubit := adjointChannel N proj1

theorem effect0_add_effect1 (N : QubitChannel) : effect0 N + effect1 N = 1 := by
  unfold effect0 effect1 adjointChannel
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ a : Fin N.k,
      star (N.kraus a) * proj0 * N.kraus a + star (N.kraus a) * proj1 * N.kraus a =
      star (N.kraus a) * N.kraus a := by
    intro a
    rw [← add_mul, ← mul_add, proj0_add_proj1, mul_one]
  simp_rw [hterm]
  exact N.tp

theorem proj0_isHermitian : proj0.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]

theorem effect0_isHermitian (N : QubitChannel) : (effect0 N).IsHermitian := by
  change star (effect0 N) = effect0 N
  unfold effect0 adjointChannel
  rw [star_sum]
  apply sum_congr rfl
  intro a _
  rw [Matrix.star_mul, Matrix.star_mul, star_star,
      show star proj0 = proj0 from proj0_isHermitian, mul_assoc]

/-- Quadratic form `⟨v | M | v⟩` on `ℂ²`. -/
def quadForm (M : Mat Qubit) (v : Qubit → ℂ) : ℂ :=
  ∑ i : Qubit, ∑ j : Qubit, star (v i) * M i j * v j

theorem quadForm_proj0_nonneg (v : Qubit → ℂ) :
    (quadForm proj0 v).re = ‖v 0‖ ^ 2 := by
  unfold quadForm proj0
  simp [Fin.sum_univ_two, Complex.star_def, mul_comm, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re]

theorem quadForm_proj1_nonneg (v : Qubit → ℂ) :
    (quadForm proj1 v).re = ‖v 1‖ ^ 2 := by
  unfold quadForm proj1
  simp [Fin.sum_univ_two, Complex.star_def, mul_comm, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re]

theorem quadForm_conj (K M : Mat Qubit) (v : Qubit → ℂ) :
    quadForm (star K * M * K) v = quadForm M (K *ᵥ v) := by
  unfold quadForm
  simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply, Matrix.mulVec, dotProduct,
    star_add, star_mul']
  ring

theorem quadForm_adjoint (N : QubitChannel) (M : Mat Qubit) (v : Qubit → ℂ) :
    quadForm (adjointChannel N M) v =
    ∑ a : Fin N.k, quadForm M (N.kraus a *ᵥ v) := by
  have hsum : quadForm (adjointChannel N M) v =
      ∑ a : Fin N.k, quadForm (star (N.kraus a) * M * N.kraus a) v := by
    unfold quadForm adjointChannel
    simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro a _; exact Finset.sum_comm
  rw [hsum]
  apply sum_congr rfl
  intro a _
  exact quadForm_conj (N.kraus a) M v

theorem quadForm_applyChannel (N : QubitChannel) (P : Mat Qubit) (v : Qubit → ℂ) :
    quadForm (applyChannel N P) v =
    ∑ a : Fin N.k, quadForm P (star (N.kraus a) *ᵥ v) := by
  have hsum : quadForm (applyChannel N P) v =
      ∑ a : Fin N.k, quadForm (N.kraus a * P * star (N.kraus a)) v := by
    unfold quadForm applyChannel
    simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro a _; exact Finset.sum_comm
  rw [hsum]
  apply sum_congr rfl
  intro a _
  simpa only [star_star] using quadForm_conj (star (N.kraus a)) P v

theorem trace_dual (N : QubitChannel) (A B : Mat Qubit) :
    (applyChannel N A * B).trace = (A * adjointChannel N B).trace := by
  unfold applyChannel adjointChannel
  rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply sum_congr rfl; intro a _
  calc (N.kraus a * A * star (N.kraus a) * B).trace
      = (N.kraus a * (A * star (N.kraus a) * B)).trace := by simp only [mul_assoc]
    _ = ((A * star (N.kraus a) * B) * N.kraus a).trace := Matrix.trace_mul_comm _ _
    _ = (A * (star (N.kraus a) * B * N.kraus a)).trace := by simp only [mul_assoc]

theorem trace_conj_sq (U : Gate Qubit) (M : Mat Qubit) :
    ((U.val * M * star U.val) * (U.val * M * star U.val)).trace = (M * M).trace := by
  have hV : star U.val * U.val = 1 := U.prop.1
  calc ((U.val * M * star U.val) * (U.val * M * star U.val)).trace
      = (U.val * M * (star U.val * U.val) * M * star U.val).trace := by simp only [mul_assoc]
    _ = (U.val * (M * M) * star U.val).trace := by rw [hV, mul_one]; simp only [mul_assoc]
    _ = (M * M).trace := by rw [Matrix.trace_mul_cycle, hV, one_mul]

theorem quadForm_effect0_bounds (N : QubitChannel) (v : Qubit → ℂ) :
    0 ≤ (quadForm (effect0 N) v).re ∧
    (quadForm (effect0 N) v).re ≤ ∑ i : Qubit, ‖v i‖ ^ 2 := by
  have h0 : 0 ≤ (quadForm (effect0 N) v).re := by
    unfold effect0
    rw [quadForm_adjoint, Complex.re_sum]
    refine sum_nonneg fun a _ => ?_
    rw [quadForm_proj0_nonneg]; exact sq_nonneg _
  have h1 : 0 ≤ (quadForm (effect1 N) v).re := by
    unfold effect1
    rw [quadForm_adjoint, Complex.re_sum]
    refine sum_nonneg fun a _ => ?_
    rw [quadForm_proj1_nonneg]; exact sq_nonneg _
  have hsum : (quadForm (effect0 N) v).re + (quadForm (effect1 N) v).re = ∑ i : Qubit, ‖v i‖ ^ 2 := by
    have hadd : quadForm (effect0 N) v + quadForm (effect1 N) v = quadForm 1 v := by
      rw [← effect0_add_effect1 N]
      unfold quadForm
      rw [← Finset.sum_add_distrib]
      apply sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply sum_congr rfl; intro j _
      simp only [Matrix.add_apply]; ring
    have hre : (quadForm (effect0 N) v).re + (quadForm (effect1 N) v).re = (quadForm 1 v).re := by
      rw [← Complex.add_re, hadd]
    rw [hre]
    unfold quadForm
    simp [Fin.sum_univ_two, Complex.star_def, mul_comm, Complex.mul_conj',
          ← Complex.ofReal_pow, Complex.ofReal_re]
  exact ⟨h0, by linarith⟩

/-! ## 2. Concrete `2 × 2` Spectral Decomposition and Nonunital Positivity -/

/-- Swap unitary `X = σ_x ∈ U(2)` to order eigenvalues `λ_+ ≥ λ_-`. -/
def pauliXGate : Gate Qubit :=
  ⟨pauli 1, by
    rw [unitary.mem_iff, pauli_star, pauli_sq]
    exact ⟨rfl, rfl⟩⟩

/-- Raw spectral unitary from Mathlib's `Matrix.IsHermitian.eigenvectorUnitary`,
reordered so column `0` has the larger eigenvalue `lamHi N ≥ lamLo N`. -/
def eigOrderSwap (N : QubitChannel) : Bool :=
  decide ((effect0_isHermitian N).eigenvalues 0 < (effect0_isHermitian N).eigenvalues 1)

/-- Larger eigenvalue `λ_+` of `M_0 = N†(|0⟩⟨0|)`. -/
def lamHi (N : QubitChannel) : ℝ :=
  max ((effect0_isHermitian N).eigenvalues 0) ((effect0_isHermitian N).eigenvalues 1)

/-- Smaller eigenvalue `λ_-` of `M_0 = N†(|0⟩⟨0|)`. -/
def lamLo (N : QubitChannel) : ℝ :=
  min ((effect0_isHermitian N).eigenvalues 0) ((effect0_isHermitian N).eigenvalues 1)

/-- Concrete effective replacement probability `γ_eff = 1 - (λ_+ - λ_-)` (Eq. 4). -/
def gammaEff (N : QubitChannel) : ℝ := rate (lamHi N) (lamLo N)

/-- Concrete fill bias `q = λ_- / γ_eff` (Eq. 9). -/
def fillBias (N : QubitChannel) : ℝ := bias (lamHi N) (lamLo N)

/-- Concrete eigenbasis unitary `V ∈ U(2)` mapping `|v_j⟩ ↦ |j⟩`, so `V M_0 V† = diag(λ_+, λ_-)`. -/
def eigenUnitary (N : QubitChannel) : Gate Qubit :=
  let U0 : Gate Qubit := ⟨((effect0_isHermitian N).eigenvectorUnitary : Mat Qubit),
    (effect0_isHermitian N).eigenvectorUnitary.prop⟩
  if eigOrderSwap N then pauliXGate * star U0 else star U0

/-- Exact diagonalization `V M_0 V† = diag(λ_+, λ_-)` for every concrete `QubitChannel`. -/
theorem eigenUnitary_diag_effect0 (N : QubitChannel) :
    (eigenUnitary N).val * effect0 N * star (eigenUnitary N).val =
    Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)] := by
  let hH := effect0_isHermitian N
  let U0 : Gate Qubit := ⟨(hH.eigenvectorUnitary : Mat Qubit), hH.eigenvectorUnitary.prop⟩
  have hspec : effect0 N =
      U0.val * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U0.val :=
    hH.spectral_theorem
  have hbase : star U0.val * effect0 N * U0.val =
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    calc star U0.val * effect0 N * U0.val
        = star U0.val * (U0.val * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U0.val) * U0.val :=
            congrArg (fun X => star U0.val * X * U0.val) hspec
      _ = (star U0.val * U0.val) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (star U0.val * U0.val) := by
            simp only [mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
            rw [U0.prop.1, one_mul, mul_one]
  unfold eigenUnitary lamHi lamLo eigOrderSwap
  dsimp only
  by_cases hlt : hH.eigenvalues 0 < hH.eigenvalues 1
  · simp only [hlt, decide_true, ↓reduceIte]
    rw [max_eq_right hlt.le, min_eq_left hlt.le]
    have hmul : (pauliXGate * star U0).val * effect0 N * star (pauliXGate * star U0).val =
        pauli 1 * (star U0.val * effect0 N * U0.val) * pauli 1 := by
      simp only [Submonoid.coe_mul, unitary.coe_star, Matrix.star_mul, star_star, pauliXGate,
        pauli_star, mul_assoc]
    rw [hmul, hbase]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hge : hH.eigenvalues 1 ≤ hH.eigenvalues 0 := le_of_not_gt hlt
    rw [max_eq_left hge, min_eq_right hge]
    have hmul : (star U0).val * effect0 N * star (star U0).val =
        star U0.val * effect0 N * U0.val := by
      simp only [unitary.coe_star, star_star]
    rw [hmul, hbase]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact eigenvalue bounds `0 ≤ λ_- ≤ λ_+ ≤ 1` for every concrete CPTP channel. -/
theorem lam_bounds (N : QubitChannel) :
    0 ≤ lamLo N ∧ lamLo N ≤ lamHi N ∧ lamHi N ≤ 1 := by
  have hdiag := eigenUnitary_diag_effect0 N
  have hquad : ∀ k : Qubit,
      (quadForm (effect0 N) (fun i => star ((eigenUnitary N).val k i))).re =
      if k = 0 then lamHi N else lamLo N := by
    intro k
    let v : Qubit → ℂ := fun i => star ((eigenUnitary N).val k i)
    have hq : quadForm (effect0 N) v =
        ((eigenUnitary N).val * effect0 N * star (eigenUnitary N).val) k k := by
      unfold quadForm
      simp only [Matrix.mul_apply, Matrix.star_apply, v, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hq, hdiag]
    fin_cases k <;> simp
  have hv_norm : ∀ k : Qubit,
      ∑ i : Qubit, ‖star ((eigenUnitary N).val k i)‖ ^ 2 = 1 := by
    intro k
    have hU := congrFun (congrFun (eigenUnitary N).prop.2 k) k
    have hre := congrArg Complex.re hU
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at hre
    rw [← hre]
    apply sum_congr rfl
    intro i _
    rw [norm_star, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hb0 := quadForm_effect0_bounds N (fun i => star ((eigenUnitary N).val 0 i))
  have hb1 := quadForm_effect0_bounds N (fun i => star ((eigenUnitary N).val 1 i))
  rw [hquad 0, if_pos rfl, hv_norm 0] at hb0
  rw [hquad 1, if_neg (by decide), hv_norm 1] at hb1
  exact ⟨hb1.1, min_le_max, hb0.2⟩

/-- Exact diagonalization of `effect1 N`: `V M_1 V† = diag(1 - λ_+, 1 - λ_-)`. -/
theorem eigenUnitary_diag_effect1 (N : QubitChannel) :
    (eigenUnitary N).val * effect1 N * star (eigenUnitary N).val =
    Matrix.diagonal ![(1 - lamHi N : ℂ), (1 - lamLo N : ℂ)] := by
  have hsum : (eigenUnitary N).val * effect0 N * star (eigenUnitary N).val +
      (eigenUnitary N).val * effect1 N * star (eigenUnitary N).val = 1 := by
    rw [← add_mul, ← mul_add, effect0_add_effect1 N, mul_one, (eigenUnitary N).prop.2]
  rw [eigenUnitary_diag_effect0 N] at hsum
  ext i j
  have hij := congrFun (congrFun hsum i) j
  simp only [Matrix.add_apply] at hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linear_combination hij

/-- Concrete matrix-level Eq. (9) effect decomposition:
`M_0 = (1 - γ_eff) V†|0⟩⟨0|V + (γ_eff q) I`,
`M_1 = (1 - γ_eff) V†|1⟩⟨1|V + (γ_eff (1 - q)) I`. -/
theorem concrete_effects_decomposition (N : QubitChannel) :
    let V := (eigenUnitary N).val
    let g := gammaEff N
    let q := fillBias N
    effect0 N = ((1 - g : ℝ) : ℂ) • (star V * proj0 * V) + ((g * q : ℝ) : ℂ) • (1 : Mat Qubit) ∧
    effect1 N = ((1 - g : ℝ) : ℂ) • (star V * proj1 * V) + ((g * (1 - q) : ℝ) : ℂ) • (1 : Mat Qubit) := by
  intro V g q
  have ⟨hlo, hle, hhi⟩ := lam_bounds N
  have hrb := rate_bounds hlo hle hhi
  have hgq : g * q = lamLo N := hrb.2.2.2.2
  have h1mg : 1 - g = lamHi N - lamLo N := by unfold g gammaEff rate; ring
  have hV1 : star V * V = 1 := (eigenUnitary N).prop.1
  have hV2 : V * star V = 1 := (eigenUnitary N).prop.2
  have hconj : ∀ A B : Mat Qubit, V * A * star V = V * B * star V → A = B := by
    intro A B h
    have h1 := congrArg (fun X => star V * X * V) h
    calc A = (star V * V) * A * (star V * V) := by rw [hV1, one_mul, mul_one]
      _ = star V * (V * A * star V) * V := by simp only [mul_assoc]
      _ = star V * (V * B * star V) * V := h1
      _ = (star V * V) * B * (star V * V) := by simp only [mul_assoc]
      _ = B := by rw [hV1, one_mul, mul_one]
  constructor
  · apply hconj
    rw [eigenUnitary_diag_effect0 N, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, mul_one, hV2]
    have hV0 : V * (star V * proj0 * V) * star V = proj0 := by
      calc V * (star V * proj0 * V) * star V
          = (V * star V) * proj0 * (V * star V) := by simp only [mul_assoc]
        _ = proj0 := by rw [hV2, one_mul, mul_one]
    rw [hV0, hgq, h1mg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]
  · apply hconj
    rw [eigenUnitary_diag_effect1 N, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, mul_one, hV2]
    have hV1p : V * (star V * proj1 * V) * star V = proj1 := by
      calc V * (star V * proj1 * V) * star V
          = (V * star V) * proj1 * (V * star V) := by simp only [mul_assoc]
        _ = proj1 := by rw [hV2, one_mul, mul_one]
    have hg1mq : g * (1 - q) = 1 - lamHi N := by
      have : g * (1 - q) = g - g * q := by ring
      rw [this, hgq]; unfold g gammaEff rate; ring
    rw [hV1p, hg1mq, h1mg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj1]

/-- **Concrete Nonunital Positivity Theorem (Theorem 2, main text line 255 / SM line 557):**
For EVERY concrete CPTP qubit channel `N`, if `N(I) ≠ I` then `0 < gammaEff N`! -/
theorem nonunital_gammaEff_pos (N : QubitChannel) (hnon : applyChannel N 1 ≠ 1) :
    0 < gammaEff N := by
  have ⟨hlo, hle, hhi⟩ := lam_bounds N
  have hge0 : 0 ≤ gammaEff N := (rate_bounds hlo hle hhi).1
  by_contra hnot
  have hg0 : gammaEff N = 0 := le_antisymm (not_lt.mp hnot) hge0
  have hhi1 : lamHi N = 1 := by unfold gammaEff rate at hg0; linarith
  have hlo0 : lamLo N = 0 := by unfold gammaEff rate at hg0; linarith
  let V := (eigenUnitary N).val
  let ρ0 : Mat Qubit := applyChannel N (star V * proj0 * V)
  let ρ1 : Mat Qubit := applyChannel N (star V * proj1 * V)
  have hsum_ρ : ρ0 + ρ1 = applyChannel N 1 := by
    unfold ρ0 ρ1 applyChannel
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl; intro a _
    have hVsum : star V * proj0 * V + star V * proj1 * V = 1 := by
      rw [← add_mul, ← mul_add, proj0_add_proj1, mul_one, (eigenUnitary N).prop.1]
    rw [← add_mul, ← mul_add, hVsum]
  have htr_conj : ∀ (P E : Mat Qubit),
      (star V * P * V * E).trace = (P * (V * E * star V)).trace := by
    intro P E
    calc (star V * P * V * E).trace
        = (star V * (P * (V * E))).trace := by simp only [mul_assoc]
      _ = ((P * (V * E)) * star V).trace := Matrix.trace_mul_comm _ _
      _ = (P * (V * E * star V)).trace := by simp only [mul_assoc]
  have hρ0_11 : ρ0 1 1 = 0 := by
    have h1 : (ρ0 * proj1).trace = ρ0 1 1 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj1, Fin.sum_univ_two]
    rw [← h1, trace_dual]
    change (star V * proj0 * V * effect1 N).trace = 0
    rw [htr_conj, eigenUnitary_diag_effect1 N]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj0, hhi1, Fin.sum_univ_two]
  have hρ0_00 : ρ0 0 0 = 1 := by
    have h1 : (ρ0 * proj0).trace = ρ0 0 0 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj0, Fin.sum_univ_two]
    rw [← h1, trace_dual]
    change (star V * proj0 * V * effect0 N).trace = 1
    rw [htr_conj, eigenUnitary_diag_effect0 N]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj0, hhi1, Fin.sum_univ_two]
  have hρ1_00 : ρ1 0 0 = 0 := by
    have h1 : (ρ1 * proj0).trace = ρ1 0 0 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj0, Fin.sum_univ_two]
    rw [← h1, trace_dual]
    change (star V * proj1 * V * effect0 N).trace = 0
    rw [htr_conj, eigenUnitary_diag_effect0 N]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj1, hlo0, Fin.sum_univ_two]
  have hρ1_11 : ρ1 1 1 = 1 := by
    have h1 : (ρ1 * proj1).trace = ρ1 1 1 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj1, Fin.sum_univ_two]
    rw [← h1, trace_dual]
    change (star V * proj1 * V * effect1 N).trace = 1
    rw [htr_conj, eigenUnitary_diag_effect1 N]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, proj1, hlo0, Fin.sum_univ_two]
  have hρ_psd : ∀ (P : Mat Qubit) (_ : ∀ w, 0 ≤ (quadForm P w).re) (w : Qubit → ℂ),
      0 ≤ (quadForm (applyChannel N P) w).re := by
    intro P hP w
    rw [quadForm_applyChannel, Complex.re_sum]
    exact sum_nonneg fun a _ => hP _
  have hρ0_herm : ρ0.IsHermitian := by
    change star ρ0 = ρ0
    unfold ρ0 applyChannel
    rw [star_sum]
    apply sum_congr rfl; intro a _
    simp only [Matrix.star_mul, star_star, show star proj0 = proj0 from proj0_isHermitian, mul_assoc]
  have hρ1_herm : ρ1.IsHermitian := by
    have hp1 : star proj1 = proj1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj1]
    change star ρ1 = ρ1
    unfold ρ1 applyChannel
    rw [star_sum]
    apply sum_congr rfl; intro a _
    simp only [Matrix.star_mul, star_star, hp1, mul_assoc]
  have hpsd_zero_off : ∀ (M : Mat Qubit), M.IsHermitian →
      (∀ w, 0 ≤ (quadForm M w).re) → (M 0 0 = 0 ∨ M 1 1 = 0) → M 0 1 = 0 ∧ M 1 0 = 0 := by
    intro M hMh hMp hz
    have h10 : M 1 0 = star (M 0 1) := by
      have := congrFun (congrFun hMh 1) 0
      simpa [Matrix.conjTranspose_apply] using this.symm
    have h01 : M 0 1 = 0 := by
      by_contra hne
      rcases hz with h00 | h11
      · let c := (M 1 1).re
        let t : ℝ := (|c| + 1) / ‖M 0 1‖ ^ 2
        let w : Qubit → ℂ := ![(-(t : ℂ)) * M 0 1, 1]
        have hnn := hMp w
        have hq : (quadForm M w).re = -2 * (t * ‖M 0 1‖ ^ 2) + c := by
          unfold quadForm
          simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            h00, h10, mul_zero, zero_mul, zero_add, mul_one, one_mul, star_one, star_mul',
            star_neg, Complex.star_def, map_mul, map_neg, map_one, Complex.conj_ofReal,
            Complex.add_re, Complex.neg_re, c]
          have hnm2 : (starRingEnd ℂ (M 0 1) * M 0 1).re = ‖M 0 1‖ ^ 2 := by
            rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          have h1 : ((-(t : ℂ) * starRingEnd ℂ (M 0 1)) * M 0 1).re = -(t * ‖M 0 1‖ ^ 2) := by
            rw [mul_assoc, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, hnm2]
          have h2 : (starRingEnd ℂ (M 0 1) * (-(t : ℂ) * M 0 1)).re = -(t * ‖M 0 1‖ ^ 2) := by
            have : starRingEnd ℂ (M 0 1) * (-(t : ℂ) * M 0 1) = (-(t : ℂ)) * (starRingEnd ℂ (M 0 1) * M 0 1) := by ring
            rw [this, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, hnm2]
          have h1' : (-(starRingEnd ℂ (M 0 1) * (t : ℂ)) * M 0 1).re = -(t * ‖M 0 1‖ ^ 2) := by
            convert h1 using 2; ring
          linarith
        rw [hq] at hnn
        have hpos : 0 < ‖M 0 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        have hmul : t * ‖M 0 1‖ ^ 2 = |c| + 1 := div_mul_cancel₀ _ hpos.ne'
        rw [hmul] at hnn
        linarith [le_abs_self c, abs_nonneg c]
      · let c := (M 0 0).re
        let t : ℝ := (|c| + 1) / ‖M 0 1‖ ^ 2
        let w : Qubit → ℂ := ![1, (-(t : ℂ)) * star (M 0 1)]
        have hnn := hMp w
        have hq : (quadForm M w).re = c - 2 * (t * ‖M 0 1‖ ^ 2) := by
          unfold quadForm
          simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            h11, h10, mul_zero, zero_mul, add_zero, mul_one, one_mul, star_one, star_mul',
            star_neg, star_star, Complex.star_def, map_mul, map_neg, map_one,
            RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal,
            Complex.add_re, c]
          have hnm : (M 0 1 * starRingEnd ℂ (M 0 1)).re = ‖M 0 1‖ ^ 2 := by
            rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          have h1 : (M 0 1 * (-(t : ℂ) * starRingEnd ℂ (M 0 1))).re = -(t * ‖M 0 1‖ ^ 2) := by
            have : M 0 1 * (-(t : ℂ) * starRingEnd ℂ (M 0 1)) = (-(t : ℂ)) * (M 0 1 * starRingEnd ℂ (M 0 1)) := by ring
            rw [this, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, hnm]
          have h2 : (-(t : ℂ) * M 0 1 * starRingEnd ℂ (M 0 1)).re = -(t * ‖M 0 1‖ ^ 2) := by
            rw [mul_assoc, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, hnm]
          linarith
        rw [hq] at hnn
        have hpos : 0 < ‖M 0 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        have hmul : t * ‖M 0 1‖ ^ 2 = |c| + 1 := div_mul_cancel₀ _ hpos.ne'
        rw [hmul] at hnn
        linarith [le_abs_self c, abs_nonneg c]
    exact ⟨h01, by rw [h10, h01, star_zero]⟩
  have hP0_psd : ∀ w, 0 ≤ (quadForm (star V * proj0 * V) w).re := by
    intro w
    rw [quadForm_conj V proj0 w, quadForm_proj0_nonneg]; exact sq_nonneg _
  have hP1_psd : ∀ w, 0 ≤ (quadForm (star V * proj1 * V) w).re := by
    intro w
    rw [quadForm_conj V proj1 w, quadForm_proj1_nonneg]; exact sq_nonneg _
  have h0_off := hpsd_zero_off ρ0 hρ0_herm (hρ_psd _ hP0_psd) (Or.inr hρ0_11)
  have h1_off := hpsd_zero_off ρ1 hρ1_herm (hρ_psd _ hP1_psd) (Or.inl hρ1_00)
  have hρ0_eq : ρ0 = proj0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, hρ0_00, hρ0_11, h0_off.1, h0_off.2]
  have hρ1_eq : ρ1 = proj1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, hρ1_00, hρ1_11, h1_off.1, h1_off.2]
  apply hnon
  rw [← hsum_ρ, hρ0_eq, hρ1_eq, proj0_add_proj1]

/-! ## 3. Concrete `n`-Qubit Entangled Noisy Born Distribution and Eq. (S53) -/

/-- Exact `n`-qubit noisy Born output probability `P_{ψ, N}(x) = ⟨ψ | ⨂_v M_{x_v} | ψ⟩`
for ANY (possibly entangled) `n`-qubit state `ψ : State V` and concrete CPTP channel `N`. -/
def noisyBorn {V : Type} [DecidableEq V] [Fintype V]
    (N : QubitChannel) (ψ : State V) (x : V → Bool) : ℝ :=
  (∑ a : Config V, ∑ b : Config V,
    star (ψ a) * (∏ v : V, (if x v then effect1 N else effect0 N) (a v) (b v)) * ψ b).re

/-- Exact diagonalization identity for entangled states:
applying `N^{⊗n}` and measuring in `Z` gives the exact readout mixture applied to the
ideal Born distribution of `V^{⊗n} |ψ⟩`. -/
theorem noisyBorn_eq_readout_push {V : Type} [DecidableEq V] [Fintype V]
    (N : QubitChannel) (ψ : State V) (x : V → Bool) :
    noisyBorn N ψ x =
    ∑ y : V → Bool,
      bornProb (applyAllSingles (fun _ => eigenUnitary N) ψ) y *
        ∏ v : V, readout (lamHi N) (lamLo N) (y v) (x v) := by
  let Vg := eigenUnitary N
  let Vm := Vg.val
  let dVal (b : Bool) (q : Qubit) : ℝ :=
    readout (lamHi N) (lamLo N) (qubitToBool q) b
  -- Express `(if b then effect1 N else effect0 N)` via `V† diag(dVal b) V`
  have hM : ∀ (b : Bool) (i j : Qubit),
      (if b then effect1 N else effect0 N) i j =
      ∑ q : Qubit, star (Vm q i) * ((dVal b q : ℝ) : ℂ) * Vm q j := by
    intro b i j
    have hdiag : (if b then effect1 N else effect0 N) =
        star Vm * Matrix.diagonal (fun q => ((dVal b q : ℝ) : ℂ)) * Vm := by
      have hV : Vm * (if b then effect1 N else effect0 N) * star Vm =
          Matrix.diagonal (fun q => ((dVal b q : ℝ) : ℂ)) := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eigenUnitary_diag_effect0 N]
          ext r c; fin_cases r <;> fin_cases c <;> simp [dVal, readout, bit, qubitToBool]
        · simp only [↓reduceIte]
          rw [eigenUnitary_diag_effect1 N]
          ext r c; fin_cases r <;> fin_cases c <;> simp [dVal, readout, bit, qubitToBool]
      calc (if b then effect1 N else effect0 N)
          = (star Vm * Vm) * (if b then effect1 N else effect0 N) * (star Vm * Vm) := by
              rw [Vg.prop.1, one_mul, mul_one]
        _ = star Vm * (Vm * (if b then effect1 N else effect0 N) * star Vm) * Vm := by
              simp only [mul_assoc]
        _ = star Vm * Matrix.diagonal (fun q => ((dVal b q : ℝ) : ℂ)) * Vm := by rw [hV]
    rw [hdiag]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro q _
    rw [Finset.sum_eq_single q]
    · simp [mul_assoc]
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (mem_univ _) h
  -- Expand the product `∏ v, M_{x v} (a v) (b v)` into a sum over `q : Config V`
  have hprod : ∀ a b : Config V,
      (∏ v : V, (if x v then effect1 N else effect0 N) (a v) (b v)) =
      ∑ q : Config V,
        (∏ v : V, star (Vm (q v) (a v))) *
        ((∏ v : V, dVal (x v) (q v) : ℝ) : ℂ) *
        (∏ v : V, Vm (q v) (b v)) := by
    intro a b
    simp_rw [hM, Fintype.prod_sum]
    apply sum_congr rfl
    intro q _
    simp only [Complex.ofReal_prod, Finset.prod_mul_distrib]
  -- Substitute into `noisyBorn` and collapse sums over `a` and `b` using `applyAllSingles_apply`
  unfold noisyBorn
  simp_rw [hprod, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 1; arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  -- Now outer sum is over `q : Config V`, inner over `b` then `a`
  have hterm : ∀ q : Config V,
      (∑ b : Config V, ∑ a : Config V,
        star (ψ a) * ((∏ v : V, star (Vm (q v) (a v))) *
          ((∏ v : V, dVal (x v) (q v) : ℝ) : ℂ) * (∏ v : V, Vm (q v) (b v))) * ψ b).re =
      ‖applyAllSingles (fun _ => Vg) ψ q‖ ^ 2 * ∏ v : V, dVal (x v) (q v) := by
    intro q
    have hfac :
        (∑ b : Config V, ∑ a : Config V,
          star (ψ a) * ((∏ v : V, star (Vm (q v) (a v))) *
            ((∏ v : V, dVal (x v) (q v) : ℝ) : ℂ) * (∏ v : V, Vm (q v) (b v))) * ψ b) =
        ((∏ v : V, dVal (x v) (q v) : ℝ) : ℂ) *
          (star (applyAllSingles (fun _ => Vg) ψ q) * applyAllSingles (fun _ => Vg) ψ q) := by
      rw [applyAllSingles_apply, star_sum]
      simp_rw [star_mul', star_prod, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro b _
      ring
    rw [hfac, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  rw [Complex.re_sum]
  simp_rw [hterm]
  rw [← Equiv.sum_comp (configBoolEquiv V)]
  apply sum_congr rfl
  intro y _
  unfold bornProb dVal
  congr 1
  apply prod_congr rfl
  intro v _
  have hqb : qubitToBool (configBoolEquiv V y v) = y v := by
    cases h : y v <;> simp [configBoolEquiv, boolToQubit, qubitToBool, h]
  rw [hqb]

/-- **Concrete SM Eq. (S53) (`sm:fill`) for entangled states:**
`noisyBorn N ψ x = ∑_{S ⊆ V} maskWeight γ_eff S * retained p_{V^{⊗n} ψ} S x * ∏_{v ∈ S} bit q (x v)`. -/
theorem noisyBorn_eq_mask_mixture {V : Type} [DecidableEq V] [Fintype V]
    (N : QubitChannel) (ψ : State V) (x : V → Bool) :
    noisyBorn N ψ x =
    ∑ S ∈ (univ : Finset V).powerset,
      maskWeight (gammaEff N) S *
        retained (bornProb (applyAllSingles (fun _ => eigenUnitary N) ψ)) S x *
        ∏ v ∈ S, bit (fillBias N) (x v) := by
  have ⟨hlo, hle, hhi⟩ := lam_bounds N
  rw [noisyBorn_eq_readout_push N ψ x]
  exact mask_expansion hlo hle hhi (bornProb (applyAllSingles (fun _ => eigenUnitary N) ψ)) x

/-! ## 4. Concrete Reduction of Theorem 2 (`thm:channel`) to Retained-Site TV (Theorem 1) -/

/-- Fill kernel appending independent `Bernoulli(q)` bits on the erased set `S = univ \ T`
to a retained sample on `↥(univ \ S) → Bool`. -/
def fillKernel {V : Type} [DecidableEq V] [Fintype V]
    (q : ℝ) (S : Finset V) (z : ↥(univ \ S) → Bool) (x : V → Bool) : ℝ :=
  (if agreeOn (univ \ S) (pad (univ \ S) z) x then 1 else 0) *
  ∏ v ∈ S, bit q (x v)

theorem fillKernel_stochastic {V : Type} [DecidableEq V] [Fintype V]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (S : Finset V) :
    Stochastic (fillKernel q S) := by
  constructor
  · intro z x
    unfold fillKernel
    refine mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun v _ => ?_)
    cases x v <;> simp [bit] <;> linarith
  · intro z
    unfold fillKernel
    -- Sum over `x` agreeing with `z` on `univ \ S` is just summing `∏ v ∈ S, bit q (x v)` over `↥S → Bool`
    let eqv : (↥S → Bool) ≃ {x : V → Bool // agreeOn (univ \ S) (pad (univ \ S) z) x} :=
      { toFun := fun s => ⟨fun v => if h : v ∈ S then s ⟨v, h⟩ else pad (univ \ S) z v, by
          intro v hv; have hnot : v ∉ S := (mem_sdiff.mp hv).2; simp [hnot]⟩
        invFun := fun x v => x.1 v.1
        left_inv := fun s => by funext v; simp [v.2]
        right_inv := fun x => by
          apply Subtype.ext; funext v
          by_cases hv : v ∈ S
          · simp [hv]
          · simp only [hv, ↓reduceDIte]
            exact (x.2 v (mem_sdiff.mpr ⟨mem_univ v, hv⟩)).symm }
    rw [← Finset.sum_filter_of_ne (p := fun x => agreeOn (univ \ S) (pad (univ \ S) z) x)]
    · have hclean : ∀ x ∈ univ.filter (fun x => agreeOn (univ \ S) (pad (univ \ S) z) x),
          (if agreeOn (univ \ S) (pad (univ \ S) z) x then (1 : ℝ) else 0) * ∏ v ∈ S, bit q (x v) =
          ∏ v ∈ S, bit q (x v) := fun x hx => by rw [if_pos (mem_filter.mp hx).2, one_mul]
      rw [sum_congr rfl hclean]
      -- Reindex by `s : ↥S → Bool`
      have hbij : ∑ x ∈ univ.filter (fun x => agreeOn (univ \ S) (pad (univ \ S) z) x),
          ∏ v ∈ S, bit q (x v) = ∑ s : ↥S → Bool, ∏ v : ↥S, bit q (s v) := by
        refine Finset.sum_bij (fun x hx => fun v : ↥S => x v.1) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          funext v
          by_cases hv : v ∈ S
          · exact congrFun heq ⟨v, hv⟩
          · have h1 := (mem_filter.mp hx₁).2 v (mem_sdiff.mpr ⟨mem_univ v, hv⟩)
            have h2 := (mem_filter.mp hx₂).2 v (mem_sdiff.mpr ⟨mem_univ v, hv⟩)
            exact h1.trans h2.symm
        · intro s _
          refine ⟨(eqv s).1, mem_filter.mpr ⟨mem_univ _, (eqv s).2⟩, ?_⟩
          funext v; simp [eqv, v.2]
        · intro x _
          exact (Finset.prod_coe_sort S (fun v => bit q (x v))).symm
      rw [hbij, ← Fintype.prod_sum]
      apply prod_eq_one
      intro v _
      simp [Fintype.sum_bool, bit]
    · intro x _ hne
      by_cases h : agreeOn (univ \ S) (pad (univ \ S) z) x
      · exact h
      · exact absurd (by simp [h]) hne

/-- Exact match between `push (marginalDist p (univ \ S)) (fillKernel q S)` and the
`S`-term of `mask_expansion`! -/
theorem push_marginalDist_fillKernel {V : Type} [DecidableEq V] [Fintype V]
    (p : (V → Bool) → ℝ) (q : ℝ) (S : Finset V) (x : V → Bool) :
    push (marginalDist p (univ \ S)) (fillKernel q S) x =
    retained p S x * ∏ v ∈ S, bit q (x v) := by
  unfold push fillKernel
  let z0 : ↥(univ \ S) → Bool := Paper.Seeded.Sampler.restrict (univ \ S) x
  have huniq : ∀ z : ↥(univ \ S) → Bool,
      agreeOn (univ \ S) (pad (univ \ S) z) x ↔ z = z0 := by
    intro z
    constructor
    · intro hag; funext v
      have := hag v.1 v.2
      simpa [pad, z0, Paper.Seeded.Sampler.restrict, v.2] using this.symm
    · rintro rfl v hv; simp [pad, z0, Paper.Seeded.Sampler.restrict, hv]
  rw [Finset.sum_eq_single z0]
  · rw [if_pos ((huniq z0).mpr rfl), one_mul]
    congr 1
    unfold marginalDist marginalOn retained
    have hfilt : ∀ y : V → Bool,
        (∏ v ∈ univ \ S, if y v = x v then (1 : ℝ) else 0) =
        if agreeOn (univ \ S) (pad (univ \ S) z0) y then 1 else 0 := by
      intro y
      by_cases hag : agreeOn (univ \ S) (pad (univ \ S) z0) y
      · rw [if_pos hag]
        apply prod_eq_one; intro v hv
        have := hag v hv
        simp only [pad, z0, Paper.Seeded.Sampler.restrict, hv, ↓reduceDIte] at this
        simp [this]
      · rw [if_neg hag]
        have hex : ∃ v ∈ univ \ S, y v ≠ x v := by
          by_contra hnot
          push_neg at hnot
          apply hag; intro v hv; simp [pad, z0, Paper.Seeded.Sampler.restrict, hv, hnot v hv]
        rcases hex with ⟨v, hv, hne⟩
        exact Finset.prod_eq_zero hv (if_neg hne)
    simp_rw [hfilt, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  · intro z _ hne; rw [if_neg (fun h => hne ((huniq z).mp h)), zero_mul, mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-- Concrete classical output law `Q_{U, N, w}` of the row sampler for a general channel `N`:
absorb `V^{⊗n}` into `U'`, sample mask `S ~ Bernoulli(γ_eff)`, run `rowSampler` on `T = Sᶜ`,
and fill `S` independently with `bit (fillBias N)`. -/
def channelSamplerLaw {L d : ℕ} (N : QubitChannel) (w : ℕ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) : (Site L → Bool) → ℝ :=
  let p' := bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U))
  push (fun S : Finset (Site L) => maskWeight (gammaEff N) S)
    (fun S => push (rowSampler p' (univ \ S) w) (fillKernel (fillBias N) S))

/-- **Concrete Reduction of Theorem 2 (`thm:channel`) to Retained-Site TV (Theorem 1):**
For ANY concrete CPTP qubit channel `N` and ANY `L ≥ 2, d ≥ 2`,
`E_U TV(P_{U, N}, Q_{U, N, w}) ≤ ∑_S maskWeight γ_eff S * E_U TV(p_{U, Sᶜ}, q_{U, Sᶜ, w})`
under the concrete Haar probability measure `circuitHaar` on `U(4)^{#gates}`! -/
theorem noisyCircuit_tv_reduction {L d : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d)
    (N : QubitChannel) (w : ℕ)
    (hIntOut : Integrable (fun U =>
      tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U))
      (circuitHaar (Fin (circuitEdges L d).length)))
    (hIntRet : ∀ S : Finset (Site L), Integrable (fun U =>
      tv (marginalDist (circuitBorn L d U) (univ \ S))
         (rowSampler (circuitBorn L d U) (univ \ S) w))
      (circuitHaar (Fin (circuitEdges L d).length))) :
    (∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
    ∑ S : Finset (Site L), maskWeight (gammaEff N) S *
      (∫ U, tv (marginalDist (circuitBorn L d U) (univ \ S))
               (rowSampler (circuitBorn L d U) (univ \ S) w)
        ∂circuitHaar (Fin (circuitEdges L d).length)) := by
  have ⟨hlo, hle, hhi⟩ := lam_bounds N
  have hrb : 0 ≤ gammaEff N ∧ gammaEff N ≤ 1 ∧ 0 ≤ fillBias N ∧ fillBias N ≤ 1 ∧
      gammaEff N * fillBias N = lamLo N := rate_bounds hlo hle hhi
  have hmw_nn : ∀ S : Finset (Site L), 0 ≤ maskWeight (gammaEff N) S := fun S =>
    mul_nonneg (pow_nonneg hrb.1 _) (pow_nonneg (by linarith [hrb.2.1]) _)
  -- Step 1: pointwise TV contraction via `tv_readout` and `noisyBorn_eq_mask_mixture`
  have hpt : ∀ U,
      tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U) ≤
      ∑ S : Finset (Site L), maskWeight (gammaEff N) S *
        tv (marginalDist (bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U))) (univ \ S))
           (rowSampler (bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U))) (univ \ S) w) := by
    intro U
    let p' := bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U))
    have htrue : noisyBorn N (circuitState L d U) =
        push (fun S : Finset (Site L) => maskWeight (gammaEff N) S)
          (fun S => push (marginalDist p' (univ \ S)) (fillKernel (fillBias N) S)) := by
      funext x
      rw [noisyBorn_eq_mask_mixture N (circuitState L d U) x]
      change _ = ∑ S : Finset (Site L), maskWeight (gammaEff N) S *
        push (marginalDist p' (univ \ S)) (fillKernel (fillBias N) S) x
      rw [Finset.powerset_univ]
      apply sum_congr rfl; intro S _
      rw [push_marginalDist_fillKernel p' (fillBias N) S x, mul_assoc]
    rw [htrue]
    exact tv_readout hmw_nn (fun S => marginalDist p' (univ \ S))
      (fun S => rowSampler p' (univ \ S) w) (fun S => fillKernel (fillBias N) S)
      (fun S => fillKernel_stochastic hrb.2.2.1 hrb.2.2.2.1 S)
  -- Step 2: absorb `V^{⊗n}` into the last touching gates via `circuitState_absorb_singles`
  let Lmult : Fin (circuitEdges L d).length → Gate EdgeSpace :=
    absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd) (fun _ => eigenUnitary N)
  let shiftEquiv : (Fin (circuitEdges L d).length → Gate EdgeSpace) ≃ᵐ
                   (Fin (circuitEdges L d).length → Gate EdgeSpace) :=
    (Homeomorph.piCongrRight fun k => Homeomorph.mulLeft (Lmult k)).toMeasurableEquiv
  have hshift_apply : ∀ U k, shiftEquiv U k = Lmult k * U k := fun _ _ => rfl
  have habsorb : ∀ U,
      bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U)) =
      circuitBorn L d (shiftEquiv U) := by
    intro U
    unfold circuitBorn
    rw [circuitState_absorb_singles hL hd (fun _ => eigenUnitary N) U]
    rfl
  -- Step 3: `shiftEquiv` preserves `circuitHaar` by left-invariance of `haarU4`!
  have hmp : MeasurePreserving shiftEquiv (circuitHaar (Fin (circuitEdges L d).length))
      (circuitHaar (Fin (circuitEdges L d).length)) := by
    unfold circuitHaar
    exact MeasureTheory.measurePreserving_pi (fun _ => haarU4) (fun _ => haarU4)
      (fun k => measurePreserving_mul_left haarU4 (Lmult k))
  have hIntShift : ∀ S : Finset (Site L), Integrable (fun U =>
      maskWeight (gammaEff N) S *
        tv (marginalDist (circuitBorn L d (shiftEquiv U)) (univ \ S))
           (rowSampler (circuitBorn L d (shiftEquiv U)) (univ \ S) w))
      (circuitHaar (Fin (circuitEdges L d).length)) := by
    intro S
    have hcomp := (hmp.integrable_comp_emb shiftEquiv.measurableEmbedding).mpr (hIntRet S)
    exact hcomp.const_mul _
  have hIntSum := integrable_finset_sum univ (fun S _ => hIntShift S)
  have hpt' : ∀ U,
      tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U) ≤
      ∑ S : Finset (Site L), maskWeight (gammaEff N) S *
        tv (marginalDist (circuitBorn L d (shiftEquiv U)) (univ \ S))
           (rowSampler (circuitBorn L d (shiftEquiv U)) (univ \ S) w) := by
    intro U; simpa only [habsorb U] using hpt U
  calc (∫ U, tv (noisyBorn N (circuitState L d U)) (channelSamplerLaw N w U)
          ∂circuitHaar (Fin (circuitEdges L d).length))
      ≤ ∫ U, (∑ S : Finset (Site L), maskWeight (gammaEff N) S *
          tv (marginalDist (circuitBorn L d (shiftEquiv U)) (univ \ S))
             (rowSampler (circuitBorn L d (shiftEquiv U)) (univ \ S) w))
          ∂circuitHaar (Fin (circuitEdges L d).length) :=
        integral_mono hIntOut hIntSum hpt'
    _ = ∑ S : Finset (Site L), maskWeight (gammaEff N) S *
          (∫ U, tv (marginalDist (circuitBorn L d (shiftEquiv U)) (univ \ S))
                   (rowSampler (circuitBorn L d (shiftEquiv U)) (univ \ S) w)
            ∂circuitHaar (Fin (circuitEdges L d).length)) := by
        rw [integral_finset_sum _ (fun S _ => hIntShift S)]
        apply sum_congr rfl; intro S _
        exact integral_const_mul _ _
    _ = ∑ S : Finset (Site L), maskWeight (gammaEff N) S *
          (∫ U, tv (marginalDist (circuitBorn L d U) (univ \ S))
                   (rowSampler (circuitBorn L d U) (univ \ S) w)
            ∂circuitHaar (Fin (circuitEdges L d).length)) := by
        apply sum_congr rfl; intro S _
        congr 1
        exact hmp.integral_comp'
          (fun U => tv (marginalDist (circuitBorn L d U) (univ \ S))
                       (rowSampler (circuitBorn L d U) (univ \ S) w))

/-! ## 5. Concrete Bloch Representation (SM Section VII.B: Eqs. S54–S56 & Table I) -/

/-- Real Pauli matrices `σ_1 = X, σ_2 = Y, σ_3 = Z` indexed by `Fin 3`. -/
def sigma (k : Fin 3) : Mat Qubit := pauli ⟨k.1 + 1, by omega⟩

private lemma sigma_zero : sigma 0 = pauli 1 := rfl
private lemma sigma_one : sigma 1 = pauli 2 := rfl
private lemma sigma_two : sigma 2 = pauli 3 := rfl

private lemma csqrt_mul {x : ℝ} (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- Density matrix `ρ(u) = (1/2) (I + u · σ)` for a Bloch vector `u : Fin 3 → ℝ`. -/
def blochDensity (u : Fin 3 → ℝ) : Mat Qubit :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : Mat Qubit) + ∑ k : Fin 3, ((u k : ℝ) : ℂ) • sigma k)

/-- Bloch affine parameters `(A, t)` of a concrete CPTP channel `N`:
`t_i = Re Tr(σ_i N(I/2))`, `A_{ij} = (1/2) Re Tr(σ_i N(σ_j))`. -/
def blochShift (N : QubitChannel) (i : Fin 3) : ℝ :=
  (sigma i * applyChannel N (((1 / 2 : ℝ) : ℂ) • (1 : Mat Qubit))).trace.re

def blochLinear (N : QubitChannel) (i j : Fin 3) : ℝ :=
  ((1 / 2 : ℝ) * (sigma i * applyChannel N (sigma j)).trace.re)

/-- Vector `a = Aᵀ e_z` governing `M_0 = (1/2)[(1 + t_z) I + a · σ]` (Eq. S54). -/
def readoutBloch (N : QubitChannel) (j : Fin 3) : ℝ := blochLinear N 2 j

/-- Squared Euclidean norm `‖v‖₂²` on `ℝ³`. -/
def normSq3 (v : Fin 3 → ℝ) : ℝ := ∑ k : Fin 3, (v k) ^ 2

/-- **SM Eq. (S54):** `M_0 = (1/2)[(1 + t_z) I + a · σ]` and exact eigenvalue formulas
`λ_+ = (1 + t_z + ‖a‖₂)/2`, `λ_- = (1 + t_z - ‖a‖₂)/2`, `γ_eff = 1 - ‖a‖₂`,
`γ_eff * q = (γ_eff + t_z)/2`. -/
theorem effect0_bloch_formula (N : QubitChannel) :
    let tz := blochShift N 2
    let a := readoutBloch N
    effect0 N = ((1 / 2 : ℝ) : ℂ) • ((((1 + tz : ℝ) : ℂ) • (1 : Mat Qubit)) +
      ∑ k : Fin 3, ((a k : ℝ) : ℂ) • sigma k) ∧
    gammaEff N = 1 - Real.sqrt (normSq3 a) ∧
    gammaEff N * fillBias N = (gammaEff N + tz) / 2 := by
  intro tz a
  -- Express any Hermitian `2 × 2` matrix `M` in the Pauli basis `{I, X, Y, Z}` via traces!
  have hpauli_expand : ∀ (M : Mat Qubit), M.IsHermitian →
      M = ((1 / 2 : ℝ) : ℂ) • (((M.trace.re : ℝ) : ℂ) • (1 : Mat Qubit) +
        ∑ k : Fin 3, (((M * sigma k).trace.re : ℝ) : ℂ) • sigma k) := by
    intro M hM
    have h00 : (M 0 0).im = 0 := by
      have := congrFun (congrFun hM 0) 0
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at this
      linarith
    have h11 : (M 1 1).im = 0 := by
      have := congrFun (congrFun hM 1) 1
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at this
      linarith
    have h10 : M 1 0 = star (M 0 1) := by
      have := congrFun (congrFun hM 1) 0
      simpa [Matrix.conjTranspose_apply] using this.symm
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Fin.sum_univ_three,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sigma_zero, sigma_one,
        sigma_two, pauli, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, h10, Complex.star_def]
      apply Complex.ext <;> simp [h00, h11, h10, Complex.star_def] <;> ring)
  -- Identify `Tr(effect0 N) = 1 + tz` and `Tr(effect0 N * sigma k) = a k`
  have hproj0_Z : proj0 = ((1 / 2 : ℝ) : ℂ) • ((1 : Mat Qubit) + sigma 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, sigma_two, pauli]; norm_num
  have htr0 : (effect0 N).trace.re = 1 + tz := by
    have h1 : (effect0 N).trace = (1 * adjointChannel N proj0).trace := by rw [one_mul]; rfl
    rw [h1, ← trace_dual, hproj0_Z, Matrix.mul_smul, mul_add, mul_one,
        Matrix.trace_smul, Matrix.trace_add]
    have htr1 : (applyChannel N 1).trace = 2 := by
      have := trace_dual N 1 1
      rw [mul_one, show adjointChannel N 1 = 1 by
        unfold adjointChannel; simpa using N.tp, mul_one] at this
      rw [this]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have htz : tz = ((1 / 2 : ℝ) : ℂ).re * (applyChannel N 1 * sigma 2).trace.re := by
      unfold tz blochShift
      have hsc : applyChannel N (((1 / 2 : ℝ) : ℂ) • (1 : Mat Qubit)) =
          ((1 / 2 : ℝ) : ℂ) • applyChannel N 1 := by
        unfold applyChannel; rw [Finset.smul_sum]; apply sum_congr rfl; intro c _
        simp [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsc, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm]
      simp [smul_eq_mul]
    rw [htr1, htz]
    simp [smul_eq_mul]; ring
  have htrk : ∀ k : Fin 3, (effect0 N * sigma k).trace.re = a k := by
    intro k
    have h1 : (effect0 N * sigma k).trace = (sigma k * adjointChannel N proj0).trace := by
      rw [Matrix.trace_mul_comm]; rfl
    rw [h1, ← trace_dual, hproj0_Z, Matrix.mul_smul, mul_add, mul_one,
        Matrix.trace_smul, Matrix.trace_add]
    have htr_sig : (applyChannel N (sigma k)).trace = 0 := by
      have := trace_dual N (sigma k) 1
      rw [mul_one, show adjointChannel N 1 = 1 by
        unfold adjointChannel; simpa using N.tp, mul_one] at this
      rw [this]
      fin_cases k <;> simp [sigma_zero, sigma_one, sigma_two, pauli, Matrix.trace, Matrix.diag,
        Fin.sum_univ_two]
    rw [htr_sig, zero_add]
    unfold a readoutBloch blochLinear
    rw [Matrix.trace_mul_comm]
    simp [smul_eq_mul]
  have hM0_eq : effect0 N = ((1 / 2 : ℝ) : ℂ) • ((((1 + tz : ℝ) : ℂ) • (1 : Mat Qubit)) +
      ∑ k : Fin 3, ((a k : ℝ) : ℂ) • sigma k) := by
    have he := hpauli_expand (effect0 N) (effect0_isHermitian N)
    rw [htr0] at he
    simp_rw [htrk] at he
    exact he
  -- Compute trace and determinant of `effect0 N` in both bases to match `λ_+ + λ_-` and `λ_+ - λ_-`!
  have hdiag := eigenUnitary_diag_effect0 N
  have htr_lam : lamHi N + lamLo N = 1 + tz := by
    have h1 : (Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)]).trace = (effect0 N).trace := by
      rw [← hdiag, Matrix.trace_mul_cycle, (eigenUnitary N).prop.1, one_mul]
    have hre := congrArg Complex.re h1
    rw [htr0] at hre
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hre
  have htr_sq : (lamHi N) ^ 2 + (lamLo N) ^ 2 = ((1 + tz) ^ 2 + normSq3 a) / 2 := by
    have hsq1 : (Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)] *
        Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)]).trace = (effect0 N * effect0 N).trace := by
      rw [← hdiag]; exact trace_conj_sq (eigenUnitary N) (effect0 N)
    have hre1 : (Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)] *
        Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)]).trace.re = (lamHi N) ^ 2 + (lamLo N) ^ 2 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sq]
    have hre2 : (effect0 N * effect0 N).trace.re = ((1 + tz) ^ 2 + normSq3 a) / 2 := by
      rw [hM0_eq]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
        sigma_zero, sigma_one, sigma_two, pauli, normSq3]
      ring
    linarith [congrArg Complex.re hsq1]
  have hdiff_sq : (lamHi N - lamLo N) ^ 2 = normSq3 a := by
    have h1 : (lamHi N + lamLo N) ^ 2 + (lamHi N - lamLo N) ^ 2 = 2 * ((lamHi N) ^ 2 + (lamLo N) ^ 2) := by ring
    rw [htr_lam, htr_sq] at h1
    linarith
  have hle : lamLo N ≤ lamHi N := (lam_bounds N).2.1
  have hdiff : lamHi N - lamLo N = Real.sqrt (normSq3 a) := by
    rw [← hdiff_sq, Real.sqrt_sq (by linarith)]
  have hgeff : gammaEff N = 1 - Real.sqrt (normSq3 a) := by
    unfold gammaEff rate; rw [hdiff]
  have hgq : gammaEff N * fillBias N = (gammaEff N + tz) / 2 := by
    have ⟨hlo, hle', hhi⟩ := lam_bounds N
    have hrb : gammaEff N * fillBias N = lamLo N := (rate_bounds hlo hle' hhi).2.2.2.2
    rw [hrb, hgeff]
    linarith
  exact ⟨hM0_eq, hgeff, hgq⟩

private lemma blochDensity_psd (u : Fin 3 → ℝ) (hu : normSq3 u ≤ 1) (w : Qubit → ℂ) :
    0 ≤ (quadForm (blochDensity u) w).re := by
  set x0 := (w 0).re; set y0 := (w 0).im
  set x1 := (w 1).re; set y1 := (w 1).im
  have hnorm : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ 1 := by
    simpa [normSq3, Fin.sum_univ_three] using hu
  have hexp : (quadForm (blochDensity u) w).re =
      ((1 + u 2) * (x0 ^ 2 + y0 ^ 2) + (1 - u 2) * (x1 ^ 2 + y1 ^ 2) +
        2 * u 0 * (x0 * x1 + y0 * y1) + 2 * u 1 * (x0 * y1 - y0 * x1)) / 2 := by
    unfold quadForm blochDensity
    simp [Fin.sum_univ_two, Fin.sum_univ_three, sigma_zero, sigma_one, sigma_two, pauli,
      Complex.star_def, x0, y0, x1, y1]
    ring
  let r0 := 2 * (x0 * x1 + y0 * y1)
  let r1 := 2 * (x0 * y1 - y0 * x1)
  let r2 := (x0 ^ 2 + y0 ^ 2) - (x1 ^ 2 + y1 ^ 2)
  let S := (x0 ^ 2 + y0 ^ 2) + (x1 ^ 2 + y1 ^ 2)
  have hr_sq : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 = S ^ 2 := by
    dsimp only [r0, r1, r2, S]; ring
  have hcs : (r0 * u 0 + r1 * u 1 + r2 * u 2) ^ 2 ≤ (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
    nlinarith [sq_nonneg (r0 * u 1 - r1 * u 0), sq_nonneg (r0 * u 2 - r2 * u 0),
               sq_nonneg (r1 * u 2 - r2 * u 1)]
  have hS0 : 0 ≤ S := by dsimp only [S]; positivity
  have hbound : -(r0 * u 0 + r1 * u 1 + r2 * u 2) ≤ S := by
    have hsq : (r0 * u 0 + r1 * u 1 + r2 * u 2) ^ 2 ≤ S ^ 2 := by
      rw [hr_sq] at hcs
      nlinarith [sq_nonneg S]
    nlinarith
  have hlin : (1 + u 2) * (x0 ^ 2 + y0 ^ 2) + (1 - u 2) * (x1 ^ 2 + y1 ^ 2) +
      2 * u 0 * (x0 * x1 + y0 * y1) + 2 * u 1 * (x0 * y1 - y0 * x1) =
      S + (r0 * u 0 + r1 * u 1 + r2 * u 2) := by
    dsimp only [r0, r1, r2, S]; ring
  rw [hexp, hlin]
  have hnn : 0 ≤ S + (r0 * u 0 + r1 * u 1 + r2 * u 2) := neg_le_iff_add_nonneg.mp hbound
  exact div_nonneg hnn (by norm_num)

private lemma applyChannel_bloch_ball (N : QubitChannel) (u : Fin 3 → ℝ) (hu : normSq3 u ≤ 1) :
    normSq3 (fun i => (∑ j : Fin 3, blochLinear N i j * u j) + blochShift N i) ≤ 1 := by
  let ρ := applyChannel N (blochDensity u)
  let v : Fin 3 → ℝ := fun i => (∑ j : Fin 3, blochLinear N i j * u j) + blochShift N i
  have hρ_tr : ρ.trace = 1 := by
    have h1 := trace_dual N (blochDensity u) 1
    rw [mul_one, show adjointChannel N 1 = 1 by unfold adjointChannel; simpa using N.tp, mul_one] at h1
    change (applyChannel N (blochDensity u)).trace = 1
    rw [h1]
    unfold blochDensity
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Fin.sum_univ_three,
      sigma_zero, sigma_one, sigma_two, pauli]
    ring
  have hρ_sig : ∀ i : Fin 3, (sigma i * ρ).trace.re = v i := by
    intro i
    unfold ρ blochDensity v blochLinear blochShift
    have hlin : applyChannel N (((1 / 2 : ℝ) : ℂ) • ((1 : Mat Qubit) + ∑ j : Fin 3, ((u j : ℝ) : ℂ) • sigma j)) =
        applyChannel N (((1 / 2 : ℝ) : ℂ) • (1 : Mat Qubit)) +
        ∑ j : Fin 3, (((1 / 2 : ℝ) * u j : ℝ) : ℂ) • applyChannel N (sigma j) := by
      unfold applyChannel
      simp only [smul_add, Finset.smul_sum, smul_smul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro c _
      simp [smul_smul]
    rw [hlin, mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_sum, Matrix.trace_sum,
        Complex.re_sum, add_comm]
    congr 1
    apply sum_congr rfl; intro j _
    rw [Matrix.mul_smul, Matrix.trace_smul]
    simp [smul_eq_mul]; ring
  have hρ_psd : ∀ w : Qubit → ℂ, 0 ≤ (quadForm ρ w).re := by
    intro w
    rw [quadForm_applyChannel, Complex.re_sum]
    exact sum_nonneg fun c _ => blochDensity_psd u hu _
  have hρ_herm : ρ.IsHermitian := by
    have hbu : star (blochDensity u) = blochDensity u := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [blochDensity, Fin.sum_univ_three, sigma_zero, sigma_one, sigma_two, pauli, Complex.star_def]; try ring)
    change star ρ = ρ
    unfold ρ applyChannel
    rw [star_sum]
    apply sum_congr rfl; intro c _
    simp only [Matrix.star_mul, star_star, hbu, mul_assoc]
  have h00_im : (ρ 0 0).im = 0 := by
    have := congrFun (congrFun hρ_herm 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at this
    linarith
  have h11_im : (ρ 1 1).im = 0 := by
    have := congrFun (congrFun hρ_herm 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at this
    linarith
  have h10 : ρ 1 0 = star (ρ 0 1) := by
    have := congrFun (congrFun hρ_herm 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hv0 : v 0 = 2 * (ρ 0 1).re := by
    rw [← hρ_sig 0]; simp [sigma_zero, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, h10, Complex.star_def]; ring
  have hv1 : v 1 = -2 * (ρ 0 1).im := by
    rw [← hρ_sig 1]; simp [sigma_one, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, h10, Complex.star_def]; ring
  have hv2 : v 2 = (ρ 0 0).re - (ρ 1 1).re := by
    rw [← hρ_sig 2]; simp [sigma_two, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]; ring
  have htr_re : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    have := congrArg Complex.re hρ_tr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using this
  have h00_nn : 0 ≤ (ρ 0 0).re := by
    have := hρ_psd ![1, 0]; simpa [quadForm, Fin.sum_univ_two] using this
  have h11_nn : 0 ≤ (ρ 1 1).re := by
    have := hρ_psd ![0, 1]; simpa [quadForm, Fin.sum_univ_two] using this
  have hdet : ‖ρ 0 1‖ ^ 2 ≤ (ρ 0 0).re * (ρ 1 1).re := by
    by_cases h00_zero : (ρ 0 0).re = 0
    · have h00c : ρ 0 0 = 0 := Complex.ext h00_zero h00_im
      rw [h00_zero, zero_mul]
      by_cases hle0 : ‖ρ 0 1‖ ^ 2 ≤ 0
      · exact hle0
      · exfalso
        have hpos : 0 < ‖ρ 0 1‖ ^ 2 := lt_of_not_ge hle0
        let t : ℝ := (|(ρ 1 1).re| + 1) / ‖ρ 0 1‖ ^ 2
        have hnn := hρ_psd ![(-(t : ℂ)) * ρ 0 1, 1]
        have hq : (quadForm ρ ![(-(t : ℂ)) * ρ 0 1, 1]).re = -2 * (t * ‖ρ 0 1‖ ^ 2) + (ρ 1 1).re := by
          unfold quadForm
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            h00c, h10, mul_zero, zero_mul, zero_add, mul_one, one_mul, star_one, star_mul',
            star_neg, Complex.star_def, map_mul, map_neg, map_one, Complex.conj_ofReal, Complex.add_re]
          have hnm : (starRingEnd ℂ (ρ 0 1) * ρ 0 1).re = ‖ρ 0 1‖ ^ 2 := by
            rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          have h1 : ((-(t : ℂ) * starRingEnd ℂ (ρ 0 1)) * ρ 0 1).re = -(t * ‖ρ 0 1‖ ^ 2) := by
            rw [mul_assoc, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, hnm]
          have h2 : (starRingEnd ℂ (ρ 0 1) * (-(t : ℂ) * ρ 0 1)).re = -(t * ‖ρ 0 1‖ ^ 2) := by
            have : starRingEnd ℂ (ρ 0 1) * (-(t : ℂ) * ρ 0 1) = (-(t : ℂ)) * (starRingEnd ℂ (ρ 0 1) * ρ 0 1) := by ring
            rw [this, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, hnm]
          linarith
        rw [hq] at hnn
        have hmul : t * ‖ρ 0 1‖ ^ 2 = |(ρ 1 1).re| + 1 := div_mul_cancel₀ _ hpos.ne'
        rw [hmul] at hnn
        linarith [le_abs_self (ρ 1 1).re, abs_nonneg (ρ 1 1).re]
    · have h00_pos : 0 < (ρ 0 0).re := lt_of_le_of_ne h00_nn (Ne.symm h00_zero)
      have hnn := hρ_psd ![-(ρ 0 1), ((ρ 0 0).re : ℂ)]
      have hq : (quadForm ρ ![-(ρ 0 1), ((ρ 0 0).re : ℂ)]).re =
          (ρ 0 0).re * ((ρ 0 0).re * (ρ 1 1).re - ‖ρ 0 1‖ ^ 2) := by
        unfold quadForm
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          h10, Complex.star_def, star_neg, Complex.conj_ofReal, Complex.sq_norm, Complex.normSq_apply]
        simp [h00_im, h11_im]; ring
      rw [hq] at hnn
      nlinarith
  have hns : normSq3 v = 4 * ‖ρ 0 1‖ ^ 2 + ((ρ 0 0).re - (ρ 1 1).re) ^ 2 := by
    simp only [normSq3, Fin.sum_univ_three, hv0, hv1, hv2, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hns]
  nlinarith

/-- Positivity of a concrete channel on opposite Bloch vectors `±u` gives
`‖A u‖₂² + ‖t‖₂² ≤ 1` and hence **SM Eq. (S55)**: `γ_eff ≥ 1 - √(1 - ‖t‖₂²)`. -/
theorem bloch_contraction_and_S55 (N : QubitChannel) :
    (∀ u : Fin 3 → ℝ, normSq3 u = 1 →
      normSq3 (fun i => ∑ j : Fin 3, blochLinear N i j * u j) + normSq3 (blochShift N) ≤ 1) ∧
    1 - Real.sqrt (1 - normSq3 (blochShift N)) ≤ gammaEff N := by
  have hmain : ∀ u : Fin 3 → ℝ, normSq3 u = 1 →
      normSq3 (fun i => ∑ j : Fin 3, blochLinear N i j * u j) + normSq3 (blochShift N) ≤ 1 := by
    intro u hu
    have hpos := applyChannel_bloch_ball N u hu.le
    have hneg_u : normSq3 (fun j => -u j) ≤ 1 := by
      rw [show normSq3 (fun j => -u j) = normSq3 u by simp [normSq3]]
      exact hu.le
    have hneg := applyChannel_bloch_ball N (fun j => -u j) hneg_u
    have havg : normSq3 (fun i => ∑ j : Fin 3, blochLinear N i j * u j) + normSq3 (blochShift N) =
        (normSq3 (fun i => (∑ j : Fin 3, blochLinear N i j * u j) + blochShift N i) +
         normSq3 (fun i => (∑ j : Fin 3, blochLinear N i j * (-u j)) + blochShift N i)) / 2 := by
      simp only [normSq3, Fin.sum_univ_three]
      ring
    linarith
  refine ⟨hmain, ?_⟩
  have hgeff := (effect0_bloch_formula N).2.1
  rw [hgeff]
  suffices hle : normSq3 (readoutBloch N) + normSq3 (blochShift N) ≤ 1 by
    have hsub : normSq3 (readoutBloch N) ≤ 1 - normSq3 (blochShift N) := by linarith
    linarith [Real.sqrt_le_sqrt hsub]
  by_cases ha0 : normSq3 (readoutBloch N) = 0
  · rw [ha0, zero_add]
    have h0 := applyChannel_bloch_ball N (fun _ => 0) (by simp [normSq3])
    have h0eq : (fun i => (∑ j : Fin 3, blochLinear N i j * (0 : ℝ)) + blochShift N i) = blochShift N := by
      funext i; simp
    rwa [h0eq] at h0
  · have hpos : 0 < normSq3 (readoutBloch N) :=
      lt_of_le_of_ne (sum_nonneg fun k _ => sq_nonneg _) (Ne.symm ha0)
    let r := Real.sqrt (normSq3 (readoutBloch N))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    let u : Fin 3 → ℝ := fun j => readoutBloch N j / r
    have hu : normSq3 u = 1 := by
      have hsq_r : r ^ 2 = normSq3 (readoutBloch N) := Real.sq_sqrt hpos.le
      calc normSq3 u = ∑ j : Fin 3, (readoutBloch N j) ^ 2 / r ^ 2 := by
            unfold normSq3 u; apply sum_congr rfl; intro j _; exact div_pow _ _ 2
        _ = normSq3 (readoutBloch N) / r ^ 2 := (Finset.sum_div _ _ _).symm
        _ = 1 := by rw [hsq_r, div_self hpos.ne']
    have hAu := hmain u hu
    have hz_term : (∑ j : Fin 3, blochLinear N 2 j * u j) ^ 2 = normSq3 (readoutBloch N) := by
      have hdot : ∑ j : Fin 3, blochLinear N 2 j * u j = r := by
        calc ∑ j : Fin 3, blochLinear N 2 j * u j
            = ∑ j : Fin 3, (readoutBloch N j) ^ 2 / r := by
                apply sum_congr rfl; intro j _; unfold u readoutBloch; ring
          _ = normSq3 (readoutBloch N) / r := (Finset.sum_div _ _ _).symm
          _ = r := by rw [div_eq_iff hr_pos.ne', ← sq, Real.sq_sqrt hpos.le]
      rw [hdot, Real.sq_sqrt hpos.le]
    have hge_z : (∑ j : Fin 3, blochLinear N 2 j * u j) ^ 2 ≤
        normSq3 (fun i => ∑ j : Fin 3, blochLinear N i j * u j) := by
      unfold normSq3
      exact Finset.single_le_sum (f := fun i : Fin 3 => (∑ j : Fin 3, blochLinear N i j * u j) ^ 2)
        (fun i _ => sq_nonneg _) (mem_univ (2 : Fin 3))
    linarith

/-! ## 6. Concrete Table I Channels and Tilted Amplitude Damping (Eq. S56) -/

/-- Exact helper: compute `gammaEff` and `fillBias` directly from a diagonal `effect0 N`. -/
theorem gammaEff_bias_of_diag_effect0 (N : QubitChannel) {d0 d1 : ℝ}
    (hdiag : effect0 N = Matrix.diagonal ![(d0 : ℂ), (d1 : ℂ)]) (hle : d1 ≤ d0) :
    gammaEff N = 1 - (d0 - d1) ∧ (0 < 1 - (d0 - d1) → fillBias N = d1 / (1 - (d0 - d1))) := by
  have htr : lamHi N + lamLo N = d0 + d1 := by
    have h1 : (Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)]).trace = (effect0 N).trace := by
      rw [← eigenUnitary_diag_effect0 N, Matrix.trace_mul_cycle,
          (eigenUnitary N).prop.1, one_mul]
    rw [hdiag] at h1
    have hre := congrArg Complex.re h1
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hre
  have hsq : (lamHi N) ^ 2 + (lamLo N) ^ 2 = d0 ^ 2 + d1 ^ 2 := by
    have h1 : (Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)] *
        Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)]).trace = (effect0 N * effect0 N).trace := by
      rw [← eigenUnitary_diag_effect0 N]; exact trace_conj_sq (eigenUnitary N) (effect0 N)
    rw [hdiag] at h1
    have hre := congrArg Complex.re h1
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sq] using hre
  have hdiff_sq : (lamHi N - lamLo N) ^ 2 = (d0 - d1) ^ 2 := by
    have h1 : (lamHi N + lamLo N) ^ 2 + (lamHi N - lamLo N) ^ 2 = 2 * ((lamHi N) ^ 2 + (lamLo N) ^ 2) := by ring
    have h2 : (d0 + d1) ^ 2 + (d0 - d1) ^ 2 = 2 * (d0 ^ 2 + d1 ^ 2) := by ring
    rw [htr, hsq] at h1; linarith
  have hle_lam : lamLo N ≤ lamHi N := (lam_bounds N).2.1
  have hdiff : lamHi N - lamLo N = d0 - d1 := by
    nlinarith [sq_nonneg ((lamHi N - lamLo N) - (d0 - d1)),
               sq_nonneg ((lamHi N - lamLo N) + (d0 - d1))]
  have hhi_eq : lamHi N = d0 := by linarith
  have hlo_eq : lamLo N = d1 := by linarith
  refine ⟨by unfold gammaEff rate; rw [hhi_eq, hlo_eq], fun _ => ?_⟩
  unfold fillBias bias rate; rw [hhi_eq, hlo_eq]

/-- 1. Concrete Depolarizing channel `D_γ(ρ) = (1 - γ) ρ + (γ/2) Tr(ρ) I` (Table I row 1). -/
def depolarizingChannel (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : QubitChannel where
  k := 4
  kraus := ![((Real.sqrt (1 - 3 * γ / 4) : ℝ) : ℂ) • pauli 0,
             ((Real.sqrt (γ / 4) : ℝ) : ℂ) • pauli 1,
             ((Real.sqrt (γ / 4) : ℝ) : ℂ) • pauli 2,
             ((Real.sqrt (γ / 4) : ℝ) : ℂ) • pauli 3]
  tp := by
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pauli_star, pauli_sq, ← add_smul]
    rw [csqrt_mul (by linarith : 0 ≤ 1 - 3 * γ / 4), csqrt_mul (by linarith : 0 ≤ γ / 4)]
    have hsum : ((1 - 3 * γ / 4 : ℝ) : ℂ) + ((γ / 4 : ℝ) : ℂ) + ((γ / 4 : ℝ) : ℂ) + ((γ / 4 : ℝ) : ℂ) = 1 := by
      push_cast; ring
    rw [hsum, one_smul]

theorem table1_depolarizing {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    gammaEff (depolarizingChannel γ h0 h1) = γ ∧
    (0 < γ → fillBias (depolarizingChannel γ h0 h1) = 1 / 2) := by
  have hdiag : effect0 (depolarizingChannel γ h0 h1) =
      Matrix.diagonal ![((1 - γ / 2 : ℝ) : ℂ), ((γ / 2 : ℝ) : ℂ)] := by
    have s0 := csqrt_mul (by linarith : 0 ≤ 1 - 3 * γ / 4)
    have sγ := csqrt_mul h0
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ext i j
    unfold effect0 adjointChannel depolarizingChannel
    fin_cases i <;> fin_cases j
    · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, pauli, proj0, h4, map_ofNat]
      push_cast at s0 sγ ⊢
      linear_combination s0 + (1 / 4 : ℂ) * sγ
    · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, pauli, proj0]
    · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, pauli, proj0]
    · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, pauli, proj0, h4, map_ofNat]
      push_cast at sγ ⊢
      linear_combination (1 / 4 : ℂ) * (1 - Complex.I ^ 2) * sγ - ((γ : ℂ) / 4) * Complex.I_sq
  have hres := gammaEff_bias_of_diag_effect0 (depolarizingChannel γ h0 h1) hdiag (by linarith)
  refine ⟨by linarith [hres.1], fun hg => ?_⟩
  have h2 := hres.2 (by linarith)
  rw [h2]
  have hden : 1 - (1 - γ / 2 - γ / 2) = γ := by ring
  rw [hden]
  field_simp [hg.ne']; ring

/-- 2. Concrete Amplitude Damping channel `K_0 = |0⟩⟨0| + √(1-γ)|1⟩⟨1|`, `K_1 = √γ |0⟩⟨1|` (Table I row 2). -/
def amplitudeDampingChannel (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : QubitChannel where
  k := 2
  kraus := ![Matrix.of ![![1, 0], ![0, (Real.sqrt (1 - γ) : ℂ)]],
             Matrix.of ![![0, (Real.sqrt γ : ℂ)], ![0, 0]]]
  tp := by
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
      try (rw [csqrt_mul (by linarith), csqrt_mul h0]; push_cast; ring))

theorem table1_amplitudeDamping {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    gammaEff (amplitudeDampingChannel γ h0 h1) = γ ∧
    (0 < γ → fillBias (amplitudeDampingChannel γ h0 h1) = 1) := by
  have hdiag : effect0 (amplitudeDampingChannel γ h0 h1) =
      Matrix.diagonal ![((1 : ℝ) : ℂ), ((γ : ℝ) : ℂ)] := by
    ext i j
    unfold effect0 adjointChannel amplitudeDampingChannel
    fin_cases i <;> fin_cases j <;> (
      simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, proj0]
      try (rw [csqrt_mul h0]))
  have hres := gammaEff_bias_of_diag_effect0 (amplitudeDampingChannel γ h0 h1) hdiag h1
  refine ⟨by linarith [hres.1], fun hg => ?_⟩
  have h2 := hres.2 (by linarith)
  rw [h2]; field_simp

/-- 3. Concrete Generalized Amplitude Damping with equilibrium `s ∈ [0, 1]` (Table I row 3). -/
def genAmplitudeDampingChannel (γ s : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : QubitChannel where
  k := 4
  kraus := ![(Real.sqrt s : ℂ) • Matrix.of ![![1, 0], ![0, (Real.sqrt (1 - γ) : ℂ)]],
             (Real.sqrt s : ℂ) • Matrix.of ![![0, (Real.sqrt γ : ℂ)], ![0, 0]],
             (Real.sqrt (1 - s) : ℂ) • Matrix.of ![![(Real.sqrt (1 - γ) : ℂ), 0], ![0, 1]],
             (Real.sqrt (1 - s) : ℂ) • Matrix.of ![![0, 0], ![(Real.sqrt γ : ℂ), 0]]]
  tp := by
    have h1 := csqrt_mul hs0
    have h2 := csqrt_mul (by linarith : 0 ≤ 1 - s)
    have h3 := csqrt_mul hγ0
    have h4 := csqrt_mul (by linarith : 0 ≤ 1 - γ)
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def]
      try (
        push_cast at h1 h2 h3 h4 ⊢
        linear_combination h1 + ((Real.sqrt (1 - γ) : ℂ) ^ 2 + (Real.sqrt γ : ℂ) ^ 2) * h2 +
          (1 - (s : ℂ)) * h4 + (1 - (s : ℂ)) * h3)
      try (
        push_cast at h1 h2 h3 h4 ⊢
        linear_combination h2 + ((Real.sqrt (1 - γ) : ℂ) ^ 2 + (Real.sqrt γ : ℂ) ^ 2) * h1 +
          (s : ℂ) * h4 + (s : ℂ) * h3))

theorem table1_genAmplitudeDamping {γ s : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    gammaEff (genAmplitudeDampingChannel γ s hγ0 hγ1 hs0 hs1) = γ ∧
    (0 < γ → fillBias (genAmplitudeDampingChannel γ s hγ0 hγ1 hs0 hs1) = s) := by
  have hdiag : effect0 (genAmplitudeDampingChannel γ s hγ0 hγ1 hs0 hs1) =
      Matrix.diagonal ![((1 - γ * (1 - s) : ℝ) : ℂ), ((γ * s : ℝ) : ℂ)] := by
    have h1 := csqrt_mul hs0
    have h2 := csqrt_mul (by linarith : 0 ≤ 1 - s)
    have h3 := csqrt_mul hγ0
    have h4 := csqrt_mul (by linarith : 0 ≤ 1 - γ)
    ext i j
    unfold effect0 adjointChannel genAmplitudeDampingChannel
    fin_cases i <;> fin_cases j
    · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, proj0]
      push_cast at h1 h2 h3 h4 ⊢
      linear_combination h1 + (Real.sqrt (1 - γ) : ℂ) ^ 2 * h2 + (1 - (s : ℂ)) * h4
    · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, proj0]
    · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, proj0]
    · simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, proj0]
      push_cast at h1 h2 h3 h4 ⊢
      linear_combination (Real.sqrt γ : ℂ) ^ 2 * h1 + (s : ℂ) * h3
  have hres := gammaEff_bias_of_diag_effect0 (genAmplitudeDampingChannel γ s hγ0 hγ1 hs0 hs1)
    hdiag (by nlinarith)
  refine ⟨by linarith [hres.1], fun hg => ?_⟩
  have h2 := hres.2 (by linarith)
  rw [h2]
  have hden : 1 - (1 - γ * (1 - s) - γ * s) = γ := by ring
  rw [hden]
  field_simp [hg.ne']

/-- 4. Concrete Pauli channel `(pI, pX, pY, pZ)` (Table I row 4). -/
def pauliChannel (pI pX pY pZ : ℝ) (hI : 0 ≤ pI) (hX : 0 ≤ pX) (hY : 0 ≤ pY) (hZ : 0 ≤ pZ)
    (hsum : pI + pX + pY + pZ = 1) : QubitChannel where
  k := 4
  kraus := ![((Real.sqrt pI : ℝ) : ℂ) • pauli 0, ((Real.sqrt pX : ℝ) : ℂ) • pauli 1,
             ((Real.sqrt pY : ℝ) : ℂ) • pauli 2, ((Real.sqrt pZ : ℝ) : ℂ) • pauli 3]
  tp := by
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pauli_star, pauli_sq, ← add_smul]
    rw [csqrt_mul hI, csqrt_mul hX, csqrt_mul hY, csqrt_mul hZ]
    have hs : (pI : ℂ) + pX + pY + pZ = 1 := by exact_mod_cast hsum
    rw [hs, one_smul]

theorem table1_pauli {pI pX pY pZ : ℝ} (hI : 0 ≤ pI) (hX : 0 ≤ pX) (hY : 0 ≤ pY) (hZ : 0 ≤ pZ)
    (hsum : pI + pX + pY + pZ = 1) (hp : pX + pY ≤ 1 / 2) :
    gammaEff (pauliChannel pI pX pY pZ hI hX hY hZ hsum) = 2 * (pX + pY) ∧
    (0 < pX + pY → fillBias (pauliChannel pI pX pY pZ hI hX hY hZ hsum) = 1 / 2) := by
  have hdiag : effect0 (pauliChannel pI pX pY pZ hI hX hY hZ hsum) =
      Matrix.diagonal ![((1 - (pX + pY) : ℝ) : ℂ), ((pX + pY : ℝ) : ℂ)] := by
    have sI := csqrt_mul hI
    have sX := csqrt_mul hX
    have sY := csqrt_mul hY
    have sZ := csqrt_mul hZ
    have hsumC : (pI : ℂ) + pX + pY + pZ = 1 := by exact_mod_cast hsum
    ext i j
    unfold effect0 adjointChannel pauliChannel
    fin_cases i <;> fin_cases j <;> (
      simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, pauli, proj0]
      try linear_combination sI + sZ + hsumC
      try linear_combination sX - Complex.I ^ 2 * sY - (pY : ℂ) * Complex.I_sq)
  have hres := gammaEff_bias_of_diag_effect0 (pauliChannel pI pX pY pZ hI hX hY hZ hsum)
    hdiag (by linarith)
  refine ⟨by linarith [hres.1], fun hg => ?_⟩
  have h2 := hres.2 (by linarith)
  rw [h2]
  have hne : pX + pY ≠ 0 := by linarith
  have hden : 1 - (1 - (pX + pY) - (pX + pY)) = 2 * (pX + pY) := by ring
  rw [hden]
  field_simp [hne]; ring

/-- 5. Concrete `Z`-dephasing channel has `γ_eff = 0` (Table I row 5). -/
theorem table1_z_dephasing {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    gammaEff (pauliChannel (1 - p) 0 0 p (by linarith) le_rfl le_rfl h0 (by ring)) = 0 := by
  have h := (table1_pauli (pI := 1 - p) (pX := 0) (pY := 0) (pZ := p)
    (by linarith) le_rfl le_rfl h0 (by ring) (by norm_num)).1
  linarith

/-- 6. Concrete unitary rotation channel `ρ ↦ U ρ U†` has `γ_eff = 0` (Table I row 6). -/
def unitaryChannel (U : Gate Qubit) : QubitChannel where
  k := 1
  kraus := ![U.val]
  tp := by simp [U.prop.1]

theorem table1_unitary (U : Gate Qubit) : gammaEff (unitaryChannel U) = 0 := by
  have htr : (effect0 (unitaryChannel U)).trace = 1 := by
    unfold effect0 adjointChannel unitaryChannel
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [Matrix.trace_mul_cycle, U.prop.2, one_mul]
    simp [Matrix.trace, Matrix.diag, proj0, Fin.sum_univ_two]
  have hidem : effect0 (unitaryChannel U) * effect0 (unitaryChannel U) = effect0 (unitaryChannel U) := by
    unfold effect0 adjointChannel unitaryChannel
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    calc star U.val * proj0 * U.val * (star U.val * proj0 * U.val)
        = star U.val * proj0 * (U.val * star U.val) * proj0 * U.val := by simp only [mul_assoc]
      _ = star U.val * (proj0 * proj0) * U.val := by rw [U.prop.2, mul_one]; simp only [mul_assoc]
      _ = star U.val * proj0 * U.val := by
          congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.mul_apply, Fin.sum_univ_two]
  have hV := (eigenUnitary (unitaryChannel U)).prop.1
  have hdiag := eigenUnitary_diag_effect0 (unitaryChannel U)
  have hsum : lamHi (unitaryChannel U) + lamLo (unitaryChannel U) = 1 := by
    have h1 : (Matrix.diagonal ![(lamHi (unitaryChannel U) : ℂ), (lamLo (unitaryChannel U) : ℂ)]).trace =
        (effect0 (unitaryChannel U)).trace := by
      rw [← hdiag, Matrix.trace_mul_cycle, hV, one_mul]
    rw [htr] at h1
    have hre := congrArg Complex.re h1
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hre
  have hsq : (lamHi (unitaryChannel U)) ^ 2 + (lamLo (unitaryChannel U)) ^ 2 = 1 := by
    have h1 : (Matrix.diagonal ![(lamHi (unitaryChannel U) : ℂ), (lamLo (unitaryChannel U) : ℂ)] *
        Matrix.diagonal ![(lamHi (unitaryChannel U) : ℂ), (lamLo (unitaryChannel U) : ℂ)]).trace =
        (effect0 (unitaryChannel U) * effect0 (unitaryChannel U)).trace := by
      rw [← hdiag]; exact trace_conj_sq (eigenUnitary (unitaryChannel U)) (effect0 (unitaryChannel U))
    rw [hidem, htr] at h1
    have hre := congrArg Complex.re h1
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sq] using hre
  have hle := (lam_bounds (unitaryChannel U)).2.1
  have hdiff : lamHi (unitaryChannel U) - lamLo (unitaryChannel U) = 1 := by
    have : (lamHi (unitaryChannel U) - lamLo (unitaryChannel U)) ^ 2 = 1 := by nlinarith
    nlinarith [sq_nonneg (lamHi (unitaryChannel U) - lamLo (unitaryChannel U) - 1)]
  unfold gammaEff rate; linarith

/-- **SM Eq. (S56):** Tilted zero-temperature amplitude damping at angle `θ` to `Z` has
`γ_eff = 1 - √((1 - γ) sin² θ + (1 - γ)² cos² θ)`, satisfying `γ / 2 ≤ γ_eff ≤ γ` for every `θ`. -/
theorem tilted_damping_bounds {γ θ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    let g := 1 - Real.sqrt ((1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2)
    γ / 2 ≤ g ∧ g ≤ γ := by
  intro g
  have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hlo : (1 - γ) ^ 2 ≤ (1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2 := by
    have hdiff : (1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2 - (1 - γ) ^ 2 =
        γ * (1 - γ) * Real.sin θ ^ 2 := by nlinarith
    have hnn : 0 ≤ γ * (1 - γ) * Real.sin θ ^ 2 :=
      mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
    linarith
  have hhi : (1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2 ≤ (1 - γ / 2) ^ 2 := by
    have hle1 : (1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2 ≤ 1 - γ := by
      have hdiff : (1 - γ) - ((1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2) =
          γ * (1 - γ) * Real.cos θ ^ 2 := by nlinarith
      have hnn : 0 ≤ γ * (1 - γ) * Real.cos θ ^ 2 :=
        mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
      linarith
    nlinarith [sq_nonneg γ]
  have hsq_lo : 1 - γ ≤ Real.sqrt ((1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - γ)]
    exact Real.sqrt_le_sqrt hlo
  have hsq_hi : Real.sqrt ((1 - γ) * Real.sin θ ^ 2 + (1 - γ) ^ 2 * Real.cos θ ^ 2) ≤ 1 - γ / 2 := by
    conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - γ / 2)]
    exact Real.sqrt_le_sqrt hhi
  exact ⟨by dsimp only [g]; linarith, by dsimp only [g]; linarith⟩

/-! ## 7. Concrete Channel Perturbation Bounds (SM Line 559) -/

/-- Operator-norm perturbation of two `2 × 2` Hermitian effects `M, M'` (measured by
`|⟨v | M - M' | v⟩| ≤ ν ‖v‖²`) perturbs the ordered eigenvalues by at most `ν`,
so `|γ_eff(M) - γ_eff(M')| ≤ 2 ν` (Weyl's inequality for `2 × 2` Hermitian matrices). -/
theorem weyl_gammaEff_perturbation (N₁ N₂ : QubitChannel) {ν : ℝ}
    (hpert : ∀ v : Qubit → ℂ,
      |(quadForm (effect0 N₁) v).re - (quadForm (effect0 N₂) v).re| ≤
      ν * ∑ i : Qubit, ‖v i‖ ^ 2) :
    |gammaEff N₁ - gammaEff N₂| ≤ 2 * ν := by
  have hrayleigh : ∀ (N : QubitChannel) (v : Qubit → ℂ),
      lamLo N * (∑ i : Qubit, ‖v i‖ ^ 2) ≤ (quadForm (effect0 N) v).re ∧
      (quadForm (effect0 N) v).re ≤ lamHi N * (∑ i : Qubit, ‖v i‖ ^ 2) := by
    intro N v
    let V := (eigenUnitary N).val
    let w : Qubit → ℂ := V *ᵥ v
    have hnorm : ∑ i : Qubit, ‖w i‖ ^ 2 = ∑ i : Qubit, ‖v i‖ ^ 2 := by
      have h1 : quadForm 1 w = quadForm 1 v := by
        rw [← quadForm_conj V 1 v, mul_one, (eigenUnitary N).prop.1]
      have hre := congrArg Complex.re h1
      have hq1 : ∀ f : Qubit → ℂ, (quadForm 1 f).re = ∑ i : Qubit, ‖f i‖ ^ 2 := fun f => by
        unfold quadForm
        simp [Fin.sum_univ_two, Complex.star_def, mul_comm, Complex.mul_conj',
              ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hq1 w, hq1 v] at hre
      exact hre
    have hq : (quadForm (effect0 N) v).re = lamHi N * ‖w 0‖ ^ 2 + lamLo N * ‖w 1‖ ^ 2 := by
      have hM : effect0 N = star V * Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)] * V := by
        calc effect0 N = (star V * V) * effect0 N * (star V * V) := by
              rw [(eigenUnitary N).prop.1, one_mul, mul_one]
          _ = star V * (V * effect0 N * star V) * V := by simp only [mul_assoc]
          _ = star V * Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)] * V := by
              rw [eigenUnitary_diag_effect0 N]
      have hqa : quadForm (effect0 N) v =
          quadForm (Matrix.diagonal ![(lamHi N : ℂ), (lamLo N : ℂ)]) w := by
        rw [hM]; exact quadForm_conj V _ v
      rw [hqa]
      unfold quadForm
      have h10 : (1 : Qubit) ≠ 0 := by decide
      simp only [Fin.sum_univ_two, Matrix.diagonal_apply, ↓reduceIte, Fin.zero_ne_one, h10,
        mul_zero, zero_mul, add_zero, zero_add, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Complex.add_re]
      have h0 : (star (w 0) * (lamHi N : ℂ) * w 0).re = lamHi N * ‖w 0‖ ^ 2 := by
        have : star (w 0) * (lamHi N : ℂ) * w 0 = (lamHi N : ℂ) * (w 0 * star (w 0)) := by ring
        rw [this, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, Complex.ofReal_re]
      have h1 : (star (w 1) * (lamLo N : ℂ) * w 1).re = lamLo N * ‖w 1‖ ^ 2 := by
        have : star (w 1) * (lamLo N : ℂ) * w 1 = (lamLo N : ℂ) * (w 1 * star (w 1)) := by ring
        rw [this, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h0, h1]
    have hle := (lam_bounds N).2.1
    rw [hq, ← hnorm, Fin.sum_univ_two]
    constructor <;> nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖]
  have hunit_eig : ∀ (N : QubitChannel) (k : Qubit),
      (∑ i : Qubit, ‖star ((eigenUnitary N).val k i)‖ ^ 2 = 1) ∧
      (quadForm (effect0 N) (fun i => star ((eigenUnitary N).val k i))).re =
        if k = 0 then lamHi N else lamLo N := by
    intro N k
    constructor
    · have hU := congrFun (congrFun (eigenUnitary N).prop.2 k) k
      have hre := congrArg Complex.re hU
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
        Complex.re_sum] at hre
      rw [← hre]
      apply sum_congr rfl; intro i _
      rw [norm_star, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    · have hq : quadForm (effect0 N) (fun i => star ((eigenUnitary N).val k i)) =
          ((eigenUnitary N).val * effect0 N * star (eigenUnitary N).val) k k := by
        unfold quadForm
        simp only [Matrix.mul_apply, Matrix.star_apply, star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hq, eigenUnitary_diag_effect0 N]
      fin_cases k <;> simp
  have hhi12 : lamHi N₁ - lamHi N₂ ≤ ν := by
    let v := fun i => star ((eigenUnitary N₁).val 0 i)
    have ⟨hn, hv⟩ := hunit_eig N₁ 0; rw [if_pos rfl] at hv
    have hp := hpert v; rw [hn, mul_one, hv] at hp
    have hr := (hrayleigh N₂ v).2; rw [hn, mul_one] at hr
    linarith [(abs_le.mp hp).2]
  have hhi21 : lamHi N₂ - lamHi N₁ ≤ ν := by
    let v := fun i => star ((eigenUnitary N₂).val 0 i)
    have ⟨hn, hv⟩ := hunit_eig N₂ 0; rw [if_pos rfl] at hv
    have hp := hpert v; rw [hn, mul_one, hv] at hp
    have hr := (hrayleigh N₁ v).2; rw [hn, mul_one] at hr
    linarith [(abs_le.mp hp).1]
  have hlo12 : lamLo N₁ - lamLo N₂ ≤ ν := by
    let v := fun i => star ((eigenUnitary N₂).val 1 i)
    have ⟨hn, hv⟩ := hunit_eig N₂ 1; rw [if_neg (by decide)] at hv
    have hp := hpert v; rw [hn, mul_one, hv] at hp
    have hr := (hrayleigh N₁ v).1; rw [hn, mul_one] at hr
    linarith [(abs_le.mp hp).2]
  have hlo21 : lamLo N₂ - lamLo N₁ ≤ ν := by
    let v := fun i => star ((eigenUnitary N₁).val 1 i)
    have ⟨hn, hv⟩ := hunit_eig N₁ 1; rw [if_neg (by decide)] at hv
    have hp := hpert v; rw [hn, mul_one, hv] at hp
    have hr := (hrayleigh N₂ v).1; rw [hn, mul_one] at hr
    linarith [(abs_le.mp hp).1]
  unfold gammaEff rate
  rw [abs_le]
  constructor <;> linarith

/-- Site-dependent `n`-qubit noisy Born distribution `P_{ψ, M}(x) = ⟨ψ | ⨂_v M^{(v)}_{x_v} | ψ⟩`
allowing spatially varying readout channels `M : V → QubitChannel`. -/
def hybridNoisyBorn {V : Type} [DecidableEq V] [Fintype V]
    (M : V → QubitChannel) (ψ : State V) (x : V → Bool) : ℝ :=
  (∑ a : Config V, ∑ b : Config V,
    star (ψ a) * (∏ v : V, (if x v then effect1 (M v) else effect0 (M v)) (a v) (b v)) * ψ b).re

theorem hybridNoisyBorn_const {V : Type} [DecidableEq V] [Fintype V]
    (N : QubitChannel) (ψ : State V) :
    hybridNoisyBorn (fun _ => N) ψ = noisyBorn N ψ := rfl

/-- Single-site perturbation step: changing the readout channel at a single site `u` by at most `ν`
in effect operator norm changes the full entangled `n`-qubit output distribution by at most `ν` in TV! -/
theorem hybridNoisyBorn_site_swap {V : Type} [DecidableEq V] [Fintype V]
    (M : V → QubitChannel) (u : V) (N' : QubitChannel) (ψ : State V)
    (hψ : ∑ c : Config V, ‖ψ c‖ ^ 2 = 1) {ν : ℝ}
    (hpert : ∀ v : Qubit → ℂ,
      |(quadForm (effect0 (M u)) v).re - (quadForm (effect0 N') v).re| ≤
      ν * ∑ i : Qubit, ‖v i‖ ^ 2) :
    tv (hybridNoisyBorn M ψ) (hybridNoisyBorn (Function.update M u N') ψ) ≤ ν := by
  let Vrot : V → Gate Qubit := fun v => if v = u then 1 else eigenUnitary (M v)
  let φ : State V := applyAllSingles Vrot ψ
  let dVal (v : V) (b : Bool) (q : Qubit) : ℝ :=
    readout (lamHi (M v)) (lamLo (M v)) (qubitToBool q) b
  -- Unitarity of `applyAllSingles`: `∑ c, ‖φ c‖² = 1`
  have hφ_norm : ∑ c : Config V, ‖φ c‖ ^ 2 = 1 := by
    have hstep : ∀ (l : List V) (f : V → Gate Qubit) (χ : State V),
        ∑ c : Config V, ‖List.foldl (fun s v => applySingle v (f v) s) χ l c‖ ^ 2 =
        ∑ c : Config V, ‖χ c‖ ^ 2 := by
      intro l f
      induction l with
      | nil => intro χ; rfl
      | cons v vs ih =>
        intro χ
        simp only [List.foldl_cons]
        rw [ih]
        have hin := applySingle_inner v (f v) χ χ
        have hre := congrArg Complex.re hin
        have hsq : ∀ s : State V, (innerState s s).re = ∑ c : Config V, ‖s c‖ ^ 2 := fun s => by
          unfold innerState
          rw [Complex.re_sum]
          apply sum_congr rfl; intro c _
          rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hsq, hsq] at hre
        exact hre
    unfold φ applyAllSingles applySingleList
    rw [hstep, hψ]
  -- Exact slice formula for `hybridNoisyBorn (Function.update M u N₀) ψ x` for ANY channel `N₀` at `u`!
  let Rest := {v : V // v ≠ u}
  let embed (q' : Rest → Qubit) (a : Qubit) : Config V :=
    fun v => if h : v = u then a else q' ⟨v, h⟩
  let sliceVec (q' : Rest → Qubit) : Qubit → ℂ := fun a => φ (embed q' a)
  have hslice_formula : ∀ (N₀ : QubitChannel) (x : V → Bool),
      hybridNoisyBorn (Function.update M u N₀) ψ x =
      ∑ q' : Rest → Qubit,
        (∏ v : Rest, dVal v.1 (x v.1) (q' v)) *
        (quadForm (if x u then effect1 N₀ else effect0 N₀) (sliceVec q')).re := by
    intro N₀ x
    -- Factor each non-`u` site effect via `eigenUnitary (M v)`
    have hM_ne : ∀ (v : V) (hv : v ≠ u) (i j : Qubit),
        (if x v then effect1 (M v) else effect0 (M v)) i j =
        ∑ q : Qubit, star ((Vrot v).val q i) * ((dVal v (x v) q : ℝ) : ℂ) * (Vrot v).val q j := by
      intro v hv i j
      have hVv : Vrot v = eigenUnitary (M v) := if_neg hv
      rw [hVv]
      let Vg := eigenUnitary (M v)
      have hdiag : (if x v then effect1 (M v) else effect0 (M v)) =
          star Vg.val * Matrix.diagonal (fun q => ((dVal v (x v) q : ℝ) : ℂ)) * Vg.val := by
        have hV : Vg.val * (if x v then effect1 (M v) else effect0 (M v)) * star Vg.val =
            Matrix.diagonal (fun q => ((dVal v (x v) q : ℝ) : ℂ)) := by
          cases hxv : x v
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [eigenUnitary_diag_effect0 (M v)]
            ext r c; fin_cases r <;> fin_cases c <;> simp [dVal, readout, bit, qubitToBool]
          · simp only [↓reduceIte]
            rw [eigenUnitary_diag_effect1 (M v)]
            ext r c; fin_cases r <;> fin_cases c <;> simp [dVal, readout, bit, qubitToBool]
        calc (if x v then effect1 (M v) else effect0 (M v))
            = (star Vg.val * Vg.val) * (if x v then effect1 (M v) else effect0 (M v)) * (star Vg.val * Vg.val) := by
                rw [Vg.prop.1, one_mul, mul_one]
          _ = star Vg.val * (Vg.val * (if x v then effect1 (M v) else effect0 (M v)) * star Vg.val) * Vg.val := by
                simp only [mul_assoc]
          _ = _ := by rw [hV]
      rw [hdiag]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro q _
      rw [Finset.sum_eq_single q]
      · simp [mul_assoc, Vg]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (mem_univ _) h
    -- Express `sliceVec q' a` directly as a sum over `c : Config V`
    have hslice_eq : ∀ (q' : Rest → Qubit) (a : Qubit),
        sliceVec q' a = ∑ c : Config V,
          (if c u = a then (1 : ℂ) else 0) * (∏ v : Rest, (Vrot v.1).val (q' v) (c v.1)) * ψ c := by
      intro q' a
      change applyAllSingles Vrot ψ (embed q' a) = _
      rw [applyAllSingles_apply]
      apply sum_congr rfl; intro c _
      congr 1
      rw [← Finset.mul_prod_erase univ (fun v => (Vrot v).val (embed q' a v) (c v)) (mem_univ u)]
      have hu_fac : (Vrot u).val (embed q' a u) (c u) = if c u = a then (1 : ℂ) else 0 := by
        have h1 : embed q' a u = a := dif_pos rfl
        rw [h1]
        simp only [Vrot, ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply, eq_comm]
      rw [hu_fac]
      congr 1
      refine Finset.prod_bij (fun v hv => ⟨v, (mem_erase.mp hv).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
      · intro r _; exact ⟨r.1, mem_erase.mpr ⟨r.2, mem_univ _⟩, by ext; rfl⟩
      · intro v hv; simp [embed, (mem_erase.mp hv).1]
    -- Expand `∏ v : V, E_v (a v) (b v)` by splitting off `u` and expanding the `Rest` product
    have hprod_split : ∀ a b : Config V,
        (∏ v : V, (if x v then effect1 (Function.update M u N₀ v) else effect0 (Function.update M u N₀ v)) (a v) (b v)) =
        ∑ q' : Rest → Qubit,
          (if x u then effect1 N₀ else effect0 N₀) (a u) (b u) *
          ((∏ v : Rest, dVal v.1 (x v.1) (q' v) : ℝ) : ℂ) *
          (∏ v : Rest, star ((Vrot v.1).val (q' v) (a v.1))) *
          (∏ v : Rest, (Vrot v.1).val (q' v) (b v.1)) := by
      intro a b
      rw [← Finset.mul_prod_erase univ _ (mem_univ u)]
      have hu_eq : (if x u then effect1 (Function.update M u N₀ u) else effect0 (Function.update M u N₀ u)) (a u) (b u) =
          (if x u then effect1 N₀ else effect0 N₀) (a u) (b u) := by
        simp [Function.update_self]
      rw [hu_eq]
      have hrest : ∏ v ∈ univ.erase u,
          (if x v then effect1 (Function.update M u N₀ v) else effect0 (Function.update M u N₀ v)) (a v) (b v) =
          ∏ v : Rest, (if x v.1 then effect1 (M v.1) else effect0 (M v.1)) (a v.1) (b v.1) := by
        refine Finset.prod_bij (fun v hv => ⟨v, (mem_erase.mp hv).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
        · intro r _; exact ⟨r.1, mem_erase.mpr ⟨r.2, mem_univ _⟩, by ext; rfl⟩
        · intro v hv; simp [Function.update_of_ne (mem_erase.mp hv).1]
      rw [hrest]
      have hexp : ∏ v : Rest, (if x v.1 then effect1 (M v.1) else effect0 (M v.1)) (a v.1) (b v.1) =
          ∑ q' : Rest → Qubit,
            ((∏ v : Rest, dVal v.1 (x v.1) (q' v) : ℝ) : ℂ) *
            (∏ v : Rest, star ((Vrot v.1).val (q' v) (a v.1))) *
            (∏ v : Rest, (Vrot v.1).val (q' v) (b v.1)) := by
        have h1 : ∀ v : Rest, (if x v.1 then effect1 (M v.1) else effect0 (M v.1)) (a v.1) (b v.1) =
            ∑ q : Qubit, star ((Vrot v.1).val q (a v.1)) * ((dVal v.1 (x v.1) q : ℝ) : ℂ) * (Vrot v.1).val q (b v.1) :=
          fun v => hM_ne v.1 v.2 (a v.1) (b v.1)
        simp_rw [h1, Fintype.prod_sum]
        apply sum_congr rfl; intro q' _
        simp only [Complex.ofReal_prod, Finset.prod_mul_distrib]
        ring
      rw [hexp, Finset.mul_sum]
      apply sum_congr rfl; intro q' _; ring
    -- Substitute into `hybridNoisyBorn` and collapse sums over `a, b` into `quadForm`
    unfold hybridNoisyBorn
    simp_rw [hprod_split, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 1; arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm, Complex.re_sum]
    apply sum_congr rfl; intro q' _
    have hfac :
        (∑ b : Config V, ∑ a : Config V,
          star (ψ a) * ((if x u then effect1 N₀ else effect0 N₀) (a u) (b u) *
            ((∏ v : Rest, dVal v.1 (x v.1) (q' v) : ℝ) : ℂ) *
            (∏ v : Rest, star ((Vrot v.1).val (q' v) (a v.1))) *
            (∏ v : Rest, (Vrot v.1).val (q' v) (b v.1))) * ψ b) =
        ((∏ v : Rest, dVal v.1 (x v.1) (q' v) : ℝ) : ℂ) *
          quadForm (if x u then effect1 N₀ else effect0 N₀) (sliceVec q') := by
      unfold quadForm
      simp_rw [hslice_eq, star_sum, star_mul', star_prod, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      -- Swap sums to outer `a`, then `b`, then `i`, then `j`
      calc ∑ a : Config V, ∑ b : Config V,
            star (ψ a) * ((if x u then effect1 N₀ else effect0 N₀) (a u) (b u) *
              ((∏ v : Rest, dVal v.1 (x v.1) (q' v) : ℝ) : ℂ) *
              (∏ v : Rest, star ((Vrot v.1).val (q' v) (a v.1))) *
              (∏ v : Rest, (Vrot v.1).val (q' v) (b v.1))) * ψ b
          = ∑ a : Config V, ∑ b : Config V, ∑ i : Qubit, ∑ j : Qubit,
              ((∏ v : Rest, dVal v.1 (x v.1) (q' v) : ℝ) : ℂ) *
              (star (if a u = i then (1 : ℂ) else 0) * (∏ v : Rest, star ((Vrot v.1).val (q' v) (a v.1))) * star (ψ a) *
                (if x u then effect1 N₀ else effect0 N₀) i j *
                ((if b u = j then (1 : ℂ) else 0) * (∏ v : Rest, (Vrot v.1).val (q' v) (b v.1)) * ψ b)) := by
            apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
            rw [Finset.sum_eq_single (a u)]
            · rw [Finset.sum_eq_single (b u)]
              · simp; ring
              · intro j _ hj; simp [Ne.symm hj]
              · intro h; exact absurd (mem_univ _) h
            · intro i _ hi; apply sum_eq_zero; intro j _; simp [Ne.symm hi]
            · intro h; exact absurd (mem_univ _) h
        _ = ∑ i : Qubit, ∑ j : Qubit, ∑ a : Config V, ∑ b : Config V,
              ((∏ v : Rest, dVal v.1 (x v.1) (q' v) : ℝ) : ℂ) *
              (star (if a u = i then (1 : ℂ) else 0) * (∏ v : Rest, star ((Vrot v.1).val (q' v) (a v.1))) * star (ψ a) *
                (if x u then effect1 N₀ else effect0 N₀) i j *
                ((if b u = j then (1 : ℂ) else 0) * (∏ v : Rest, (Vrot v.1).val (q' v) (b v.1)) * ψ b)) := by
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            apply sum_congr rfl; intro i _
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = _ := by
            apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
            apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
            ring
    rw [hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Now bound `|P₁(x) - P₂(x)|` pointwise and sum over `x : V → Bool`!
  have hd_nn : ∀ (v : V) (b : Bool) (q : Qubit), 0 ≤ dVal v b q := by
    intro v b q
    have ⟨hlo, hle, hhi⟩ := lam_bounds (M v)
    unfold dVal readout bit
    cases qubitToBool q <;> cases b <;> simp <;> linarith
  have hd_sum : ∀ (v : V) (q : Qubit), ∑ b : Bool, dVal v b q = 1 := by
    intro v q
    unfold dVal readout bit
    cases qubitToBool q <;> simp [Fintype.sum_bool]
  -- Effect perturbation holds for BOTH `effect0` and `effect1` since `effect1 = 1 - effect0`
  have hpert_both : ∀ (b : Bool) (v : Qubit → ℂ),
      |(quadForm (if b then effect1 (M u) else effect0 (M u)) v).re -
       (quadForm (if b then effect1 N' else effect0 N') v).re| ≤
      ν * ∑ i : Qubit, ‖v i‖ ^ 2 := by
    intro b v
    cases b
    · simpa using hpert v
    · simp only [↓reduceIte]
      have h1 : ∀ N : QubitChannel, (quadForm (effect1 N) v).re =
          (quadForm 1 v).re - (quadForm (effect0 N) v).re := fun N => by
        have hadd : quadForm (effect0 N) v + quadForm (effect1 N) v = quadForm 1 v := by
          rw [← effect0_add_effect1 N]; unfold quadForm
          rw [← Finset.sum_add_distrib]; apply sum_congr rfl; intro i _
          rw [← Finset.sum_add_distrib]; apply sum_congr rfl; intro j _
          simp only [Matrix.add_apply]; ring
        have hre := congrArg Complex.re hadd
        rw [Complex.add_re] at hre; linarith
      rw [h1 (M u), h1 N']
      simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hpert v
  -- Sum `∑ q', ∑ a, ‖sliceVec q' a‖² = ∑ c, ‖φ c‖² = 1`
  have hslice_norm_sum : ∑ q' : Rest → Qubit, ∑ a : Qubit, ‖sliceVec q' a‖ ^ 2 = 1 := by
    let eqv : ((Rest → Qubit) × Qubit) ≃ Config V :=
      { toFun := fun p => embed p.1 p.2
        invFun := fun c => (fun r => c r.1, c u)
        left_inv := fun ⟨q', a⟩ => by
          ext r
          · simp [embed, r.2]
          · simp [embed]
        right_inv := fun c => by
          funext v; by_cases hv : v = u <;> simp [embed, hv] }
    rw [← hφ_norm, ← Equiv.sum_comp eqv, Fintype.sum_prod_type]
    rfl
  -- Sum over `x : V → Bool` using `(Rest → Bool) × Bool ≃ (V → Bool)`
  let xEqv : ((Rest → Bool) × Bool) ≃ (V → Bool) :=
    { toFun := fun p v => if h : v = u then p.2 else p.1 ⟨v, h⟩
      invFun := fun x => (fun r => x r.1, x u)
      left_inv := fun ⟨x', b⟩ => by
        ext r
        · simp [r.2]
        · simp
      right_inv := fun x => by
        funext v; by_cases hv : v = u <;> simp [hv] }
  have hM_self : Function.update M u (M u) = M := Function.update_eq_self u M
  have htv_sum : ∑ x : V → Bool,
      |hybridNoisyBorn M ψ x - hybridNoisyBorn (Function.update M u N') ψ x| ≤ 2 * ν := by
    have hpt : ∀ x : V → Bool,
        |hybridNoisyBorn M ψ x - hybridNoisyBorn (Function.update M u N') ψ x| ≤
        ∑ q' : Rest → Qubit, (∏ v : Rest, dVal v.1 (x v.1) (q' v)) *
          (ν * ∑ a : Qubit, ‖sliceVec q' a‖ ^ 2) := by
      intro x
      have hM0 := hslice_formula (M u) x
      rw [hM_self] at hM0
      rw [hM0, hslice_formula N' x, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q' _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (prod_nonneg fun v _ => hd_nn v.1 (x v.1) (q' v))]
      exact mul_le_mul_of_nonneg_left (hpert_both (x u) (sliceVec q'))
        (prod_nonneg fun v _ => hd_nn v.1 (x v.1) (q' v))
    calc ∑ x : V → Bool, |hybridNoisyBorn M ψ x - hybridNoisyBorn (Function.update M u N') ψ x|
        ≤ ∑ x : V → Bool, ∑ q' : Rest → Qubit, (∏ v : Rest, dVal v.1 (x v.1) (q' v)) *
            (ν * ∑ a : Qubit, ‖sliceVec q' a‖ ^ 2) := Finset.sum_le_sum fun x _ => hpt x
      _ = ∑ q' : Rest → Qubit, (∑ x : V → Bool, ∏ v : Rest, dVal v.1 (x v.1) (q' v)) *
            (ν * ∑ a : Qubit, ‖sliceVec q' a‖ ^ 2) := by
          rw [Finset.sum_comm]; apply sum_congr rfl; intro q' _; rw [← Finset.sum_mul]
      _ = ∑ q' : Rest → Qubit, 2 * (ν * ∑ a : Qubit, ‖sliceVec q' a‖ ^ 2) := by
          apply sum_congr rfl; intro q' _
          congr 1
          rw [← Equiv.sum_comp xEqv, Fintype.sum_prod_type]
          have hsimp : ∀ (x' : Rest → Bool) (b : Bool),
              ∏ v : Rest, dVal v.1 (xEqv (x', b) v.1) (q' v) =
              ∏ v : Rest, dVal v.1 (x' v) (q' v) := fun x' b => by
            apply prod_congr rfl; intro v _; dsimp only [xEqv]; simp [v.2]
          simp_rw [hsimp, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
            ← Finset.mul_sum]
          rw [← Fintype.prod_sum (fun v b => dVal v.1 b (q' v))]
          have hone : ∏ v : Rest, ∑ b : Bool, dVal v.1 b (q' v) = 1 :=
            prod_eq_one fun v _ => hd_sum v.1 (q' v)
          rw [hone, mul_one]; norm_num
      _ = 2 * ν := by
          simp_rw [← mul_assoc, ← Finset.mul_sum, hslice_norm_sum, mul_one]
  unfold tv
  linarith

/-- **Concrete Inhomogeneous `n`-Qubit Channel Perturbation Bound (SM Line 559):**
For ANY entangled `n`-qubit unit state `ψ` and ANY two site-dependent readout channel assignments
`M₁, M₂ : V → QubitChannel` whose single-qubit effects differ by at most `ν v` in operator norm,
`TV(P_{ψ, M₁}, P_{ψ, M₂}) ≤ ∑ v : V, ν v`! -/
theorem hybridNoisyBorn_tv_perturbation {V : Type} [DecidableEq V] [Fintype V]
    (M₁ M₂ : V → QubitChannel) (ψ : State V)
    (hψ : ∑ c : Config V, ‖ψ c‖ ^ 2 = 1) (ν : V → ℝ)
    (hpert : ∀ (u : V) (v : Qubit → ℂ),
      |(quadForm (effect0 (M₁ u)) v).re - (quadForm (effect0 (M₂ u)) v).re| ≤
      ν u * ∑ i : Qubit, ‖v i‖ ^ 2) :
    tv (hybridNoisyBorn M₁ ψ) (hybridNoisyBorn M₂ ψ) ≤ ∑ u : V, ν u := by
  let mix (S : Finset V) : V → QubitChannel := fun v => if v ∈ S then M₂ v else M₁ v
  suffices hS : ∀ S : Finset V, tv (hybridNoisyBorn M₁ ψ) (hybridNoisyBorn (mix S) ψ) ≤ ∑ u ∈ S, ν u by
    have hfull : mix univ = M₂ := by funext v; simp [mix]
    simpa [hfull] using hS univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have h0 : mix ∅ = M₁ := by funext v; simp [mix]
    rw [h0, sum_empty]
    unfold tv; simp
  | @insert u S hu ih =>
    have hstep_eq : mix (insert u S) = Function.update (mix S) u (M₂ u) := by
      funext v
      by_cases hvu : v = u
      · subst hvu; simp [mix]
      · simp [mix, hvu]
    have hMu : mix S u = M₁ u := by simp [mix, hu]
    have hstep := hybridNoisyBorn_site_swap (mix S) u (M₂ u) ψ hψ
      (by rw [hMu]; exact hpert u)
    rw [hstep_eq, Finset.sum_insert hu]
    have htri := tv_triangle (hybridNoisyBorn M₁ ψ) (hybridNoisyBorn (mix S) ψ)
      (hybridNoisyBorn (Function.update (mix S) u (M₂ u)) ψ)
    linarith

/-- **Concrete Uniform `n`-Qubit Channel Perturbation Bound (SM Line 559):**
Perturbing a single-qubit readout effect by at most `ν` in operator norm changes the full
entangled `n`-qubit noisy Born distribution by at most `n ν` in TV! -/
theorem noisyBorn_tv_perturbation {V : Type} [DecidableEq V] [Fintype V]
    (N₁ N₂ : QubitChannel) (ψ : State V)
    (hψ : ∑ c : Config V, ‖ψ c‖ ^ 2 = 1) {ν : ℝ}
    (hpert : ∀ v : Qubit → ℂ,
      |(quadForm (effect0 N₁) v).re - (quadForm (effect0 N₂) v).re| ≤
      ν * ∑ i : Qubit, ‖v i‖ ^ 2) :
    tv (noisyBorn N₁ ψ) (noisyBorn N₂ ψ) ≤ (Fintype.card V : ℝ) * ν := by
  have h := hybridNoisyBorn_tv_perturbation (fun _ => N₁) (fun _ => N₂) ψ hψ (fun _ => ν)
    (fun _ v => hpert v)
  simpa [hybridNoisyBorn_const, Finset.sum_const, nsmul_eq_mul] using h

end
end Paper.Seeded.ChannelsConcrete
