import Paper.ReviewTensorExpansion

/-!
# Expanding the gate entries in a column

A factor is a rounded matrix entry of a specific occurrence or its
conjugate. Boundary and idle tests only delete terms. Each selected gate
adds at most two factors, including in intermediate products.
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

def Entry (z : ℂ) : Prop :=
  ∃ t, ∃ g ∈ ls t, ∃ a b, z = coeff r g.2.2 a b ∨ z = star (coeff r g.2.2 a b)

theorem gate_expansion {t : Fin d} {g : WordGate L} (hg : g ∈ ls t) (u v : Hist d) :
    Expansion (Entry ls r) 2 (gateValue r t g u v) := by
  unfold gateValue
  exact Expansion.mul
    (Expansion.scalar ⟨t, g, hg, _, _, Or.inl rfl⟩)
    (Expansion.scalar ⟨t, g, hg, _, _, Or.inr rfl⟩)

private theorem indicators (E : ℂ → Prop) (u : List GaussianInt)
    (hu : ∀ z ∈ u, z = 0 ∨ z = 1) :
    Expansion E 0 (u.map GaussianInt.toComplex).prod := by
  rw [← map_list_prod]
  rcases binary_prod u hu with h|h
  · rw [h, map_zero]; exact Expansion.zero
  · rw [h, map_one]; exact Expansion.one

theorem idle_expansion (v : Site L) (u : Hist d)
    {z : List GaussianInt} (hz : z.Sublist (idleTerms ls v u)) :
    Expansion (Entry ls r) 0 (z.map GaussianInt.toComplex).prod := by
  apply indicators
  intro c hc
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp (hz.subset hc)
  split <;> simp

private theorem wire_boolean (v : Site L) (u : Hist d) :
    wire ls A i x s v u = 0 ∨ wire ls A i x s v u = 1 := by
  have h : (idleTerms ls v u).prod = 0 ∨ (idleTerms ls v u).prod = 1 := by
    apply binary_prod
    intro c hc
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hc
    split <;> simp
  simp only [idleTerms, List.prod_ofFn] at h
  unfold wire
  split_ifs <;> simp [h]

variable {j : ℕ} (a b : Fin (dim w d i))

theorem product_expansion {u : List GaussianInt} {gs : Fin d → List (WordGate L)}
    (hu : u.Sublist (wireTerms ls A w i x s j a))
    (hg : ∀ t, (gs t).Sublist (slice ls j t)) :
    Expansion (Entry ls r) (2 * ∑ t, (gs t).length)
      ((u.map GaussianInt.toComplex).prod *
        ∏ t, coefficientProduct r w i (j := j) a b t (gs t)) := by
  have hw : Expansion (Entry ls r) 0 (u.map GaussianInt.toComplex).prod := by
    apply indicators
    intro z hz
    have h := hu.subset hz
    unfold wireTerms at h
    split at h
    · obtain ⟨v,rfl⟩ := List.mem_ofFn.mp h
      exact wire_boolean _ _ _ _ _ _ _
    · contradiction
  rw [mul_sum, ← zero_add (∑ t, 2 * (gs t).length)]
  refine hw.mul (Expansion.prod _ _ _ ?_)
  intro t _
  apply Expansion.list
  intro g hg'
  exact gate_expansion ls r (List.mem_filter.mp ((hg t).subset hg')).1 _ _

theorem column_expansion (j : ℕ) :
    Expansion (Entry ls r) (2 * columnCount ls j) (decoded ls r A w i x s j a b) := by
  have h := product_expansion ls r A w i x s (j := j) a b
    (u := wireTerms ls A w i x s j a) (gs := slice ls j)
    (List.Sublist.refl _) (fun _ => List.Sublist.refl _)
  unfold decoded column
  by_cases hj : j < L <;>
    simpa only [wireTerms, coefficientProduct, hj, dif_pos, dif_neg, List.map_ofFn,
      List.prod_ofFn, Function.comp_def, List.map_nil, List.prod_nil, not_false_eq_true] using h

end
end Paper.ReviewTensor
