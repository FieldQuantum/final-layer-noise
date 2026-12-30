import FinalLayer.ManySwap

/-!
# SM S9 and Figure 4(b). Pauli fault probabilities and replacement rates

The twirl is computed on the full register, allowing the k affected qubits
to be entangled with an arbitrary finite environment. Averaging over all
nonidentity Pauli labels with fault probability p produces a replacement
coefficient 4^k p / (4^k - 1). It has the interpretation of a probability
only when at most one.
-/

set_option autoImplicit false
namespace Paper.Empirical

open Finset Matrix FinalLayer
open scoped Kronecker
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Tensor products of the concrete complex one-qubit Pauli matrices. -/
def wordMatrix (p : Word V) : Mat (Config V) := Matrix.of (stringEntry p)

omit [DecidableEq V] in
theorem word_zero : wordMatrix (fun _ : V => 0) = 1 := by
  ext x y
  simp only [wordMatrix, Matrix.of_apply, stringEntry, pauli_zero, Matrix.one_apply,
    prod_boole, mem_univ, forall_const, funext_iff]

omit [DecidableEq V] in
theorem word_star (p : Word V) : star (wordMatrix p) = wordMatrix p := by
  have h (a : PLabel) (i j : Qubit) : star (pauli a j i) = pauli a i j :=
    congrArg (fun M : Mat Qubit => M i j) (pauli_star a)
  ext x y
  simp only [Matrix.star_apply, wordMatrix, Matrix.of_apply, stringEntry, star_prod, h]

theorem word_involution (p : Word V) : wordMatrix p * wordMatrix p = 1 := by
  ext x y
  have he (i : V) : (∑ z, pauli (p i) (x i) z * pauli (p i) z (y i)) =
      if x i = y i then 1 else 0 := by
    rw [← Matrix.mul_apply, pauli_sq, Matrix.one_apply]
  rw [Matrix.mul_apply]
  simp only [wordMatrix, Matrix.of_apply, stringEntry, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => pauli (p i) (x i) z * pauli (p i) z (y i))]
  simp only [he, prod_boole, mem_univ, forall_const, Matrix.one_apply, funext_iff]

theorem word_entries (i j k l : Config V) :
    ∑ p, wordMatrix p i j * wordMatrix p k l =
      if i = l ∧ k = j then (2 : ℂ)^Fintype.card V else 0 := by
  simp only [wordMatrix, Matrix.of_apply, stringEntry, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v a => pauli a (i v) (j v) * pauli a (k v) (l v))]
  simp only [pauli_entries, Fintype.prod_ite_zero, prod_const, card_univ,
    forall_and, funext_iff]

/-- Contract the Pauli pair across a matrix block. -/
theorem word_twirl (ρ : Mat (Config V)) (i j : Config V) :
    ∑ p : Word V, (wordMatrix p * ρ * wordMatrix p) i j =
      if i = j then (2 : ℂ)^Fintype.card V * ρ.trace else 0 := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [sum_comm]
  have he (k : Config V) :
      (∑ p : Word V, ∑ l, wordMatrix p i l * ρ l k * wordMatrix p k j) =
      if i = j then (2 : ℂ)^Fintype.card V * ρ k k else 0 := by
    rw [sum_comm]
    simp_rw [mul_right_comm (wordMatrix _ _ _) (ρ _ _), ← sum_mul, word_entries]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  simp only [he]
  split <;> simp [Matrix.trace, Matrix.diag, mul_sum]

def registerPauli (p : Word V) : Mat (Config V × E) :=
  wordMatrix p ⊗ₖ (1 : Mat E)

theorem register_block (ρ : Mat (Config V × E)) (p : Word V)
    (i j : Config V) (u v : E) :
    (registerPauli (E := E) p * ρ * registerPauli (E := E) p) (i,u) (j,v) =
      (wordMatrix p * Matrix.of (fun a b => ρ (a,u) (b,v)) * wordMatrix p) i j := by
  simp [Matrix.mul_apply, registerPauli, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite]

/-- Replace the affected register by a maximally mixed state, leaving the
environment in the partial trace. This expression is linear on arbitrary ρ. -/
def replaceRegister (ρ : Mat (Config V × E)) : Mat (Config V × E) :=
  Matrix.of fun x y =>
    if x.1 = y.1 then (∑ i : Config V, ρ (i,x.2) (i,y.2)) / (2 : ℂ)^Fintype.card V
    else 0

theorem register_twirl (ρ : Mat (Config V × E)) :
    (∑ p : Word V, registerPauli p * ρ * registerPauli p) =
      ((4 : ℂ)^Fintype.card V) • replaceRegister ρ := by
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [Matrix.sum_apply]
  simp only [register_block, word_twirl, Matrix.smul_apply, smul_eq_mul, replaceRegister,
    Matrix.of_apply, Matrix.trace, Matrix.diag]
  split
  · rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow, mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))]
  · rw [mul_zero]

/-- Nonidentity-Pauli channel as printed in S9. -/
def pauliFaults (p : ℝ) (ρ : Mat (Config V × E)) : Mat (Config V × E) :=
  (1 - (p : ℂ)) • ρ + ((p : ℂ) / ((4 : ℂ)^Fintype.card V - 1)) •
    ∑ a ∈ univ.erase (fun _ : V => (0 : PLabel)), registerPauli a * ρ * registerPauli a

def replacementRate (k : ℕ) (p : ℝ) : ℝ := 4^k * p / (4^k - 1)

theorem pauli_replacement [Nonempty V] (p : ℝ) (ρ : Mat (Config V × E)) :
    pauliFaults p ρ =
      (1 - (replacementRate (Fintype.card V) p : ℂ)) • ρ +
        (replacementRate (Fintype.card V) p : ℂ) • replaceRegister ρ := by
  have hz : registerPauli (E := E) (fun _ : V => 0) = 1 := by
    rw [registerPauli, word_zero, one_kronecker_one]
  have he := sum_erase_add univ (fun a : Word V => registerPauli a * ρ * registerPauli a)
    (mem_univ (fun _ : V => 0))
  simp only [hz, one_mul, mul_one, register_twirl] at he
  have hn : (4 : ℂ)^Fintype.card V - 1 ≠ 0 := by
    have h : 1 < (4 : ℝ)^Fintype.card V :=
      one_lt_pow₀ (by norm_num) (Fintype.card_pos.ne')
    exact_mod_cast (sub_pos.mpr h).ne'
  rw [pauliFaults, eq_sub_of_add_eq he]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, replacementRate]
  push_cast
  field_simp
  ring

theorem replacement_probability {k : ℕ} (hk : 0 < k) {p : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1 - 1 / 4^k) :
    replacementRate k p ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (1 : ℝ) < 4^k := one_lt_pow₀ (by norm_num) hk.ne'
  have hd := sub_pos.mpr h
  refine ⟨div_nonneg (by positivity) hd.le, (div_le_one hd).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]

theorem one_two_rates (p : ℝ) :
    replacementRate 1 p = 4 * p / 3 ∧ replacementRate 2 p = 16 * p / 15 := by
  constructor <;> unfold replacementRate <;> ring

end
end Paper.Empirical
