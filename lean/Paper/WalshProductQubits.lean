import Paper.WalshProduct

/-!
S7, the Walsh example at single-qubit resolution. Each input pair supplies
one AND and one XOR. An operator representation by a sum of products has a
sharp exact term count and an exponential approximate bound.
-/
set_option autoImplicit false
namespace Paper.WalshProduct
open Finset Matrix
open scoped Matrix.L2OpNorm Kronecker
variable {m : ℕ}

/-- Pair equal offsets in the two halves of the measured string. -/
def pairs (x y : Bits m) := List.ofFn fun i => (x i,y i)

/-- The wire returns false for a positive sign. -/
def parity : List (Bool × Bool) → Bool
  | [] => false
  | (a,b) :: t => xor (a && b) (parity t)

/-- Execution cost in binary Boolean gates. Pair selection is wiring. -/
inductive Executes : List (Bool × Bool) → Bool → ℕ → Prop
  | nil : Executes [] false 0
  | cons (a b : Bool) {t : List (Bool × Bool)} {z : Bool} {k : ℕ}
      (h : Executes t z k) : Executes ((a,b) :: t) (xor (a && b) z) (k+2)

theorem parity_cost (t : List (Bool × Bool)) : Executes t (parity t) (2*t.length) := by
  induction t with
  | nil => exact Executes.nil
  | cons p t ih =>
    obtain ⟨a,b⟩ := p
    rw [List.length_cons, Nat.mul_succ]
    exact Executes.cons a b ih

theorem evaluate (x y : Bits m) :
    Executes (pairs x y) (parity (pairs x y)) (2*m) ∧
    (if parity (pairs x y) then (-1:ℝ) else 1) = value x y := by
  refine ⟨by simpa only [pairs, List.length_ofFn] using parity_cost (pairs x y), ?_⟩
  induction m with
  | zero => simp [pairs, parity, value]
  | succ m ih =>
    have e : pairs x y = (x 0,y 0) :: pairs (x ∘ Fin.succ) (y ∘ Fin.succ) := by
      rw [pairs, List.ofFn_succ]
      rfl
    have v : value x y = (-1 : ℝ) ^ ((x 0).toNat * (y 0).toNat) *
        value (x ∘ Fin.succ) (y ∘ Fin.succ) := by
      unfold value
      rw [Fin.sum_univ_succ, pow_add]
      rfl
    rw [e, parity, v, ← ih]
    cases x 0 <;> cases y 0 <;>
      cases parity (pairs (x ∘ Fin.succ) (y ∘ Fin.succ)) <;> norm_num

noncomputable section
abbrev LocalOp := Matrix Bool Bool ℂ

/-- A tensor product of m single-qubit matrices on their bit-string basis. -/
def qubits (A : Fin m → LocalOp) : Matrix (Bits m) (Bits m) ℂ :=
  of fun x y => ∏ i, A i (x i) (y i)

theorem qubits_diagonal (a : Fin m → Bool → ℂ) :
    qubits (fun i => diagonal (a i)) = diagonal fun x => ∏ i, a i (x i) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [qubits, of_apply, diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ j) (diagonal_apply_ne _ hj)

theorem qubits_one (m : ℕ) : qubits (fun _ : Fin m => 1) = 1 := by
  simpa only [diagonal_one, prod_const_one] using
    qubits_diagonal (m := m) (fun _ _ => 1)

theorem qubits_mul (A B : Fin m → LocalOp) :
    qubits A * qubits B = qubits fun i => A i * B i := by
  ext x y
  simp only [qubits, Matrix.mul_apply, of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i t => A i (x i) t * B i t (y i))).symm

theorem qubits_star (A : Fin m → LocalOp) :
    star (qubits A) = qubits fun i => star (A i) := by
  ext x y
  simp only [qubits, Matrix.star_apply, of_apply, star_prod]

theorem qubits_unitary {U : Fin m → LocalOp} (hU : ∀ i, U i ∈ unitary LocalOp) :
    qubits U ∈ unitary (Matrix (Bits m) (Bits m) ℂ) := by
  rw [unitary.mem_iff, qubits_star, qubits_mul, qubits_mul]
  simp only [fun i => unitary.star_mul_self_of_mem (hU i),
    fun i => unitary.mul_star_self_of_mem (hU i), qubits_one, and_self]

/-- Fully local basis changes and arbitrary local factors. -/
theorem local_product_lower {r : ℕ} {U V : Fin m → LocalOp}
    (hU : ∀ i, U i ∈ unitary LocalOp) (hV : ∀ i, V i ∈ unitary LocalOp)
    (A B : Fin r → Fin m → LocalOp) {η : ℝ}
    (h : ‖star (qubits U ⊗ₖ qubits V) * observable m * (qubits U ⊗ₖ qubits V)
      - ∑ j, qubits (A j) ⊗ₖ qubits (B j)‖ ≤ η) :
    (1 - η^2) * (2^m : ℝ) ≤ r :=
  product_basis_lower (qubits_unitary hU) (qubits_unitary hV)
    (fun j => qubits (A j)) (fun j => qubits (B j)) h

/-- Select a measured first-half bit. -/
def select (a : Bool) : LocalOp := diagonal fun t => if a = t then 1 else 0

/-- On the second half apply I or Z as specified by the first half. -/
def phase (a : Bool) : LocalOp := diagonal fun t => (-1 : ℂ) ^ (a.toNat * t.toNat)

theorem select_half (a : Bits m) :
    qubits (fun i => select (a i)) = diagonal fun x => if a = x then 1 else 0 := by
  unfold select
  rw [qubits_diagonal]
  apply congrArg (fun f : Bits m → ℂ => diagonal f)
  funext x
  by_cases h : a = x
  · subst x
    simp
  · rw [if_neg h]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem phase_half (a : Bits m) :
    qubits (fun i => phase (a i)) = diagonal (H m a) := by
  unfold phase
  rw [qubits_diagonal]
  apply congrArg (fun f : Bits m → ℂ => diagonal f)
  funext x
  simp only [H, of_apply, value, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    prod_pow_eq_pow_sum]

/-- Exactly 2^m fully local terms suffice at zero error. -/
theorem exact_decomposition (m : ℕ) :
    observable m = ∑ a : Bits m,
      qubits (fun i => select (a i)) ⊗ₖ qubits (fun i => phase (a i)) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  by_cases h : x = u
  · subst u
    simp only [observable, Matrix.sum_apply, kronecker_apply, select_half, phase_half,
      diagonal_apply_eq, diagonal_apply, Prod.mk.injEq, true_and, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, if_true]
  · simp [observable, Matrix.sum_apply, select_half, phase_half, diagonal_apply, h]

end
end Paper.WalshProduct
