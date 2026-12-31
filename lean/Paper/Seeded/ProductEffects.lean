import Paper.Seeded.ChannelsConcrete

/-!
# Local measurement effects and product readout

ArXiv SM `sm:obsprop`, Eq. `sm:minrate`. The user-specified basis rotation W
acts after the physical channel. The second rotation, `eigenUnitary`, is
obtained by diagonalizing the resulting effect at each site. They need not
coincide. The tensor identity below permits entangled input states and
different channels and bases at every site.
-/

set_option autoImplicit false
namespace Paper.Seeded.ProductEffects

open Finset Matrix FinalLayer Paper.Seeded.Circuit Paper.Seeded.ChannelsConcrete

noncomputable section

/-- Apply W immediately before computational-basis measurement. -/
def postRotate (N : QubitChannel) (W : Gate Qubit) : QubitChannel where
  k := N.k
  kraus a := W.val * N.kraus a
  tp := by
    have h (a : Fin N.k) : star (W.val * N.kraus a) * (W.val * N.kraus a) =
        star (N.kraus a) * N.kraus a := by
      rw [Matrix.star_mul, mul_assoc, ← mul_assoc (star W.val), W.prop.1, one_mul]
    simp_rw [h]
    exact N.tp

/-- The Heisenberg action of the channel with the prescribed final rotation. -/
theorem adjoint_postRotate (N : QubitChannel) (W : Gate Qubit) (A : Mat Qubit) :
    adjointChannel (postRotate N W) A = adjointChannel N (star W.val * A * W.val) := by
  unfold adjointChannel postRotate
  simp only [Matrix.star_mul, mul_assoc]

theorem effect0_postRotate (N : QubitChannel) (W : Gate Qubit) :
    effect0 (postRotate N W) = adjointChannel N (star W.val * proj0 * W.val) :=
  adjoint_postRotate N W proj0

theorem effect1_postRotate (N : QubitChannel) (W : Gate Qubit) :
    effect1 (postRotate N W) = adjointChannel N (star W.val * proj1 * W.val) :=
  adjoint_postRotate N W proj1

/-- Resolve one matrix entry of a binary effect in the ordered eigenbasis. -/
private lemma readout_entry (N : QubitChannel) (x : Bool) (a b : Qubit) :
    (if x then effect1 N else effect0 N) a b =
      ∑ q : Qubit, star ((eigenUnitary N).val q a) *
        (readout (lamHi N) (lamLo N) (qubitToBool q) x : ℂ) * (eigenUnitary N).val q b := by
  let W := (eigenUnitary N).val
  let E := if x then effect1 N else effect0 N
  let k := fun q => (readout (lamHi N) (lamLo N) (qubitToBool q) x : ℂ)
  have hd : W * E * star W = Matrix.diagonal k := by
    unfold W E k
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte, eigenUnitary_diag_effect0]
      apply congrArg Matrix.diagonal
      funext q
      fin_cases q <;> simp [readout, bit, qubitToBool]
    · simp only [↓reduceIte, eigenUnitary_diag_effect1]
      apply congrArg Matrix.diagonal
      funext q
      fin_cases q <;> simp [readout, bit, qubitToBool]
  have he : E = star W * Matrix.diagonal k * W := by
    have hi : star W * W = 1 := (eigenUnitary N).prop.1
    rw [← hd, ← mul_assoc, ← mul_assoc, hi, one_mul, mul_assoc, hi, mul_one]
  change E a b = _
  rw [he, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply]
  rfl

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Collapse the two input indices at a fixed string in the rotated basis.
The scalar r represents the product of the classical readout probabilities. -/
private lemma rotated_mass (W : V → Gate Qubit) (ψ : State V) (q : Config V) (r : ℝ) :
    (∑ b : Config V, ∑ a : Config V, star (ψ a) *
      ((∏ i, star ((W i).val (q i) (a i))) * (r : ℂ) * (∏ i, (W i).val (q i) (b i))) * ψ b).re =
    ‖applyAllSingles W ψ q‖^2 * r := by
  have h : (∑ b : Config V, ∑ a : Config V, star (ψ a) *
      ((∏ i, star ((W i).val (q i) (a i))) * (r : ℂ) * (∏ i, (W i).val (q i) (b i))) * ψ b) =
      (r : ℂ) * (star (applyAllSingles W ψ q) * applyAllSingles W ψ q) := by
    rw [applyAllSingles_apply, star_sum, sum_comm]
    simp_rw [star_mul', star_prod, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- Product-basis readout identity for arbitrary site-dependent effects.
Specializing M i to postRotate (N i) (W i) gives the physical outcome law
for the prescribed local bases of Eq. `sm:minrate`. -/
theorem hybrid_readout (M : V → QubitChannel) (ψ : State V) (x : V → Bool) :
    hybridNoisyBorn M ψ x = ∑ y : V → Bool,
      bornProb (applyAllSingles (fun i => eigenUnitary (M i)) ψ) y *
        ∏ i : V, readout (lamHi (M i)) (lamLo (M i)) (y i) (x i) := by
  let W := fun i => eigenUnitary (M i)
  let k := fun i q => readout (lamHi (M i)) (lamLo (M i)) (qubitToBool q) (x i)
  have ht (a b : Config V) :
      (∏ i, (if x i then effect1 (M i) else effect0 (M i)) (a i) (b i)) =
      ∑ q : Config V, (∏ i, star ((W i).val (q i) (a i))) *
        ((∏ i, k i (q i) : ℝ) : ℂ) * (∏ i, (W i).val (q i) (b i)) := by
    simp_rw [readout_entry, Fintype.prod_sum]
    simp only [W, k, Complex.ofReal_prod, Finset.prod_mul_distrib]
  unfold hybridNoisyBorn
  simp_rw [ht, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 1; arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm, Complex.re_sum]
  simp_rw [rotated_mass W ψ]
  rw [← Equiv.sum_comp (configBoolEquiv V)]
  apply sum_congr rfl
  intro y _
  refine congrArg (_ * ·) (prod_congr rfl (fun i _ => ?_))
  have he : qubitToBool (configBoolEquiv V y i) = y i := by
    cases h : y i <;> simp [configBoolEquiv, boolToQubit, qubitToBool, h]
  simp only [k, he]

/-! ## Basis-independent rate of depolarizing noise -/

private lemma pauli_twirl (A : Mat Qubit) :
    ∑ p : PLabel, pauli p * A * pauli p = (2 * A.trace) • (1 : Mat Qubit) := by
  ext i j
  have h (k l : Qubit) :
      ∑ p : PLabel, pauli p i l * A l k * pauli p k j =
        (if i = j ∧ k = l then (2 : ℂ) else 0) * A l k := by
    rw [← pauli_entries i l k j, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  simp_rw [h]
  by_cases he : i = j <;>
    simp [he, Matrix.one_apply, Matrix.trace, Matrix.diag, ite_mul, mul_add]

/-- The Pauli Kraus realization acts on every measurement effect, including
non-diagonal effects, by the isotropic depolarizing map. -/
theorem adjoint_depolarizing {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (A : Mat Qubit) :
    adjointChannel (depolarizingChannel γ h0 h1) A =
      (1 - (γ : ℂ)) • A + ((γ : ℂ) / 2 * A.trace) • (1 : Mat Qubit) := by
  have hsq (x : ℝ) (hx : 0 ≤ x) :
      (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]
  calc
    _ = (1 - (γ : ℂ)) • A + ((γ : ℂ) / 4) • (∑ p : PLabel, pauli p * A * pauli p) := by
      unfold adjointChannel depolarizingChannel
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, pauli_star, pauli_zero, star_one, mul_one, one_mul,
        hsq (1 - 3*γ/4) (by linarith), hsq (γ/4) (by linarith)]
      simp only [smul_add, ← add_assoc, ← add_smul]
      push_cast
      ring_nf
    _ = _ := by
      rw [pauli_twirl, smul_smul, show (γ : ℂ)/4 * (2 * A.trace) = γ/2 * A.trace by ring]

private lemma gap_sq (N : QubitChannel) :
    (lamHi N - lamLo N)^2 =
      2 * (effect0 N * effect0 N).trace.re - (effect0 N).trace.re^2 := by
  have ht : (effect0 N).trace.re = lamHi N + lamLo N := by
    have h := congrArg Matrix.trace (eigenUnitary_diag_effect0 N)
    rw [Matrix.trace_mul_cycle, (eigenUnitary N).prop.1, one_mul] at h
    rw [h]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hs : (effect0 N * effect0 N).trace.re = (lamHi N)^2 + (lamLo N)^2 := by
    rw [← trace_conj_sq (eigenUnitary N), eigenUnitary_diag_effect0]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sq]
  rw [ht, hs]
  ring

/-- Only the eigenvalue gap matters, independently of the eigenbasis. -/
theorem gammaEff_conjugate {M N : QubitChannel} (W : Gate Qubit)
    (h : effect0 M = star W.val * effect0 N * W.val) : gammaEff M = gammaEff N := by
  have hsq : (lamHi M - lamLo M)^2 = (lamHi N - lamLo N)^2 := by
    rw [gap_sq, gap_sq, h, Matrix.trace_mul_cycle (star W.val), W.prop.2, one_mul]
    have hh := trace_conj_sq (star W) (effect0 N)
    rw [unitary.coe_star, star_star] at hh
    rw [hh]
  exact congrArg (fun t : ℝ => 1 - t) ((sq_eq_sq₀
    (sub_nonneg.mpr (lam_bounds M).2.1) (sub_nonneg.mpr (lam_bounds N).2.1)).mp hsq)

/-- Depolarizing noise has the same effective rate for every local basis. -/
theorem post_depolarizing {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (W : Gate Qubit) :
    gammaEff (postRotate (depolarizingChannel γ h0 h1) W) = γ := by
  refine (gammaEff_conjugate (N := depolarizingChannel γ h0 h1) W ?_).trans
    (table1_depolarizing h0 h1).1
  rw [effect0_postRotate, effect0, adjoint_depolarizing, adjoint_depolarizing,
    Matrix.trace_mul_cycle, W.prop.2, one_mul, mul_add, add_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, mul_one, W.prop.1]

end
end Paper.Seeded.ProductEffects
