import Paper.TensorChainOracle
import Mathlib.Data.Matrix.Kronecker

/-!
# Splitting a two-qubit gate across a cut

Both indices on the first wire give four labels. The two copies can be
split independently even over the Gaussian integers.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Paper.Circuit Paper.IntegerQuery Paper.TensorCost Paper.Strip

section Single
variable {R : Type*} [Semiring R]

def leftFactor (R : Type*) [Semiring R] (k : EdgeSpace) : Matrix Qubit Qubit R :=
  Matrix.of fun a b => if (a,b) = k then 1 else 0

def rightFactor (M : Matrix EdgeSpace EdgeSpace R) (k : EdgeSpace) :
    Matrix Qubit Qubit R :=
  Matrix.of fun c d => M (k.1,c) (k.2,d)

/-- Freeze the output and input indices of the first wire. -/
theorem split_gate (M : Matrix EdgeSpace EdgeSpace R) :
    M = ∑ k : EdgeSpace, Matrix.kronecker (leftFactor R k) (rightFactor M k) := by
  ext ⟨a,c⟩ ⟨b,d⟩
  rw [Matrix.sum_apply]
  simp only [Matrix.kronecker, Matrix.kronecker_apply, leftFactor, rightFactor, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, Fintype.sum_ite_eq]

theorem split_four (M : Matrix EdgeSpace EdgeSpace R) :
    ∃ A B : Fin 4 → Matrix Qubit Qubit R, M = ∑ k, Matrix.kronecker (A k) (B k) := by
  let e : Fin 4 ≃ EdgeSpace := (finProdFinEquiv (m := 2) (n := 2)).symm
  exact ⟨fun k => leftFactor R (e k), fun k => rightFactor M (e k),
    (split_gate M).trans (Equiv.sum_comp e _).symm⟩

end Single

open scoped Classical in
/-- Minimal number of one-wire operator products in a decomposition. -/
noncomputable def operatorSchmidtRank (M : Matrix EdgeSpace EdgeSpace ℂ) : ℕ :=
  Nat.find (show ∃ n : ℕ, ∃ A B : Fin n → Matrix Qubit Qubit ℂ,
    M = ∑ k, Matrix.kronecker (A k) (B k) from ⟨4, split_four M⟩)

theorem operatorSchmidtRank_le (M : Matrix EdgeSpace EdgeSpace ℂ) :
    operatorSchmidtRank M ≤ 4 := by
  classical
  unfold operatorSchmidtRank
  exact Nat.find_min' _ (split_four M)

theorem operatorSchmidtRank_spec (M : Matrix EdgeSpace EdgeSpace ℂ) :
    ∃ A B : Fin (operatorSchmidtRank M) → Matrix Qubit Qubit ℂ,
      M = ∑ k, Matrix.kronecker (A k) (B k) := by
  classical
  unfold operatorSchmidtRank
  exact Nat.find_spec (show ∃ n : ℕ, ∃ A B : Fin n → Matrix Qubit Qubit ℂ,
    M = ∑ k, Matrix.kronecker (A k) (B k) from ⟨4, split_four M⟩)

abbrev TwinLabel := EdgeSpace × EdgeSpace

theorem twinLabel_card : Fintype.card TwinLabel = 16 := by
  simp [TwinLabel, EdgeSpace, Qubit]

variable {L d : ℕ}

def firstHalf (t : Fin d) (u : Hist d) (k : TwinLabel) : GaussianInt :=
  if (((u t.succ).1,(u t.castSucc).1), ((u t.succ).2,(u t.castSucc).2)) = k then 1 else 0

def secondHalf (t : Fin d) (g : WordGate L) (v : Hist d) (k : TwinLabel) : GaussianInt :=
  asGI (g.2.2 (k.1.1, (v t.succ).1) (k.1.2, (v t.castSucc).1)) *
    star (asGI (g.2.2 (k.2.1, (v t.succ).2) (k.2.2, (v t.castSucc).2)))

theorem split_doubled (t : Fin d) (g : WordGate L) (u v : Hist d) :
    gate t g u v = ∑ k, firstHalf t u k * secondHalf t g v k := by
  simp only [firstHalf, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, secondHalf, gate]

theorem cut_label_count (U : FinitePrecision.Gates L d)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (j : ℕ) :
    Fintype.card (Fin ((wires (queryCone L d U T w i)).filter (crosses j)).length →
      TwinLabel) ≤ 16 ^ (d*(w+2*d+1)) := by
  rw [Fintype.card_fun, twinLabel_card, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) (query_cut U T w i j)

end Paper.TensorChain
