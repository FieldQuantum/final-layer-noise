import Paper.ReviewTensorProducts

/-!
# Expansion of all partial sums of the transfer

Only gates in columns already reached can occur in the current partial
product. This yields the same bound for incomplete dot products, complete
vectors and the final scalar, with no dependence on the number of terms
chosen for a partial sum.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.TensorCost Paper.TensorChain Paper.TensorChain.Dyadic
open Paper.IntegerQuery (WordGate)
open Paper.GatePrecision (coeff)
variable {L d : ℕ} (ls : Layers L d) (r : ℕ) (A : Finset (Site L))
  (w : ℕ) (i : Site L) (x : Site L → Bool) (s : Bool)

theorem vector_expansion (j : ℕ) (b : Fin (dim w d i)) :
    Expansion (Entry ls r) (2 * used ls j) (vector ls r A w i x s j b) := by
  induction j generalizing b with
  | zero =>
    simp only [vector, Contraction.forward, Vector.getElem_ofFn]
    exact Expansion.one
  | succ j ih =>
    rw [vector_succ, used_succ, Nat.mul_add]
    exact Expansion.sum _ _ fun a _ => (ih a).mul (column_expansion ls r A w i x s a b j)

theorem sum_expansion (j : ℕ) (b : Fin (dim w d i)) (I : Finset (Fin (dim w d i))) :
    Expansion (Entry ls r) (2 * used ls (j+1))
      (∑ a ∈ I, vector ls r A w i x s j a * decoded ls r A w i x s j a b) := by
  rw [used_succ, Nat.mul_add]
  exact Expansion.sum _ _ fun a _ =>
    (vector_expansion ls r A w i x s j a).mul (column_expansion ls r A w i x s a b j)

theorem terminal_expansion (I : Finset (Fin (dim w d i))) :
    Expansion (Entry ls r) (2 * used ls L)
      (∑ a ∈ I, vector ls r A w i x s L a * (if a.val = 0 then 1 else 0)) := by
  apply Expansion.sum
  intro a _
  split
  · rw [mul_one]; exact vector_expansion _ _ _ _ _ _ _ _ _
  · rw [mul_zero]; exact Expansion.zero

theorem result_expansion :
    Expansion (Entry ls r) (2 * used ls L)
      (transfer (dim w d i) L (decoded ls r A w i x s)).1 := by
  rw [transfer, Contraction.contract, Contraction.dot_spec]
  exact terminal_expansion ls r A w i x s univ

structure Partials : Prop where
  idle : ∀ v h (u : List GaussianInt), u.Sublist (idleTerms ls v h) →
    Expansion (Entry ls r) 0 (u.map GaussianInt.toComplex).prod
  products : ∀ j < L, ∀ (a b : Fin (dim w d i)) (u : List GaussianInt)
      (gs : Fin d → List (WordGate L)), u.Sublist (wireTerms ls A w i x s j a) →
      (∀ t, (gs t).Sublist (slice ls j t)) →
      Expansion (Entry ls r) (2*(d*(L*L))) ((u.map GaussianInt.toComplex).prod *
        ∏ t, coefficientProduct r w i (j := j) a b t (gs t))
  entries : ∀ j < L, ∀ a b,
    Expansion (Entry ls r) (2*(d*(L*L))) (decoded ls r A w i x s j a b)
  vectors : ∀ j ≤ L, ∀ b,
    Expansion (Entry ls r) (2*(d*(L*L))) (vector ls r A w i x s j b)
  sums : ∀ j < L, ∀ b I, Expansion (Entry ls r) (2*(d*(L*L)))
      (∑ a ∈ I, vector ls r A w i x s j a * decoded ls r A w i x s j a b)
  endSums : ∀ I : Finset (Fin (dim w d i)), Expansion (Entry ls r) (2*(d*(L*L)))
      (∑ a ∈ I, vector ls r A w i x s L a * (if a.val = 0 then 1 else 0))
  result : Expansion (Entry ls r) (2*(d*(L*L)))
    (transfer (dim w d i) L (decoded ls r A w i x s)).1

theorem partials (hc : (List.ofFn ls).flatten.length ≤ d*(L*L)) :
    Partials ls r A w i x s where
  idle v h _ hu := idle_expansion ls r v h hu
  products _ hj a b _ _ hu hg := (product_expansion ls r A w i x s a b hu hg).widen
    (Nat.mul_le_mul_left _ ((sum_le_sum (fun t _ => (hg t).length_le)).trans
      (column_count_le ls hc hj)))
  entries j hj a b := (column_expansion ls r A w i x s a b j).widen
    (Nat.mul_le_mul_left _ (column_count_le ls hc hj))
  vectors j hj b := (vector_expansion ls r A w i x s j b).widen
    (Nat.mul_le_mul_left _ (used_bound ls hc j hj))
  sums j hj b I := (sum_expansion ls r A w i x s j b I).widen
    (Nat.mul_le_mul_left _ (used_bound ls hc _ hj))
  endSums I := (terminal_expansion ls r A w i x s I).widen
    (Nat.mul_le_mul_left _ (used_bound ls hc L le_rfl))
  result := (result_expansion ls r A w i x s).widen
    (Nat.mul_le_mul_left _ (used_bound ls hc L le_rfl))

end
end Paper.ReviewTensor
