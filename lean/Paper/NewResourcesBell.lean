import Paper.EmpiricalFault

/-!
# arXiv S11. Bell-pair realization of a flagged reset

The input register can be entangled with any finite spectator system. The
permutation exchanges the register with the first halves of fresh Bell pairs.
Tracing out both sets of ancillary wires gives the twirling channel exactly.
-/
set_option autoImplicit false
namespace Paper.NewResources
open Finset Matrix FinalLayer Paper.Empirical
open scoped Kronecker ComplexConjugate
noncomputable section

def bellKet (x : EdgeSpace) : ℂ :=
  if x.1 = x.2 then ↑((Real.sqrt 2)⁻¹) else 0

def bellPair (x y : EdgeSpace) : ℂ := bellKet x * conj (bellKet y)

theorem bell_entry (x y : EdgeSpace) :
    bellPair x y = if x.1 = x.2 ∧ y.1 = y.2 then 1/2 else 0 := by
  by_cases hx : x.1 = x.2 <;> by_cases hy : y.1 = y.2 <;>
    simp [bellPair,bellKet,hx,hy]
  rw [← sq,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem bell_normalized : ∑ i, bellPair i i = 1 := by
  simp [bell_entry,Fintype.sum_prod_type]

variable {V E : Type} [DecidableEq V] [Fintype V]

def bellPairs (V : Type) [Fintype V] : Mat (Config V × Config V) :=
  Matrix.of fun x y => ∏ i : V, bellPair (x.1 i,x.2 i) (y.1 i,y.2 i)

omit [DecidableEq V] in
theorem bell_pairs (a b c d : Config V) : bellPairs V (a,b) (c,d) =
    if a = b ∧ c = d then 1/(2:ℂ)^Fintype.card V else 0 := by
  simp only [bellPairs,Matrix.of_apply,bell_entry,Fintype.prod_ite_zero,
    prod_const,card_univ,div_pow,one_pow,forall_and,funext_iff]

def swapFirst : Equiv.Perm ((Config V × E) × Config V × Config V) where
  toFun x := ((x.2.1,x.1.2),x.1.1,x.2.2)
  invFun x := ((x.2.1,x.1.2),x.1.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def freshSwap (ρ : Mat (Config V × E)) : Mat ((Config V × E) × Config V × Config V) :=
  (ρ ⊗ₖ bellPairs V).submatrix swapFirst swapFirst

def discard {A B : Type} [Fintype B] (σ : Mat (A × B)) : Mat A :=
  Matrix.of fun i j => ∑ b : B, σ (i,b) (j,b)

theorem swap_reset (ρ : Mat (Config V × E)) :
    discard (freshSwap ρ) = replaceRegister ρ := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [discard,freshSwap,Matrix.of_apply,Fintype.sum_prod_type,
    Matrix.submatrix_apply,swapFirst,Equiv.coe_fn_mk,Matrix.kronecker_apply,
    bell_pairs,replaceRegister]
  by_cases hij : i = j
  · subst j
    simp [div_eq_mul_inv,sum_mul]
  · have h (a : Config V) : ¬ (i = a ∧ j = a) :=
      fun ha => hij (ha.1.trans ha.2.symm)
    simp [h,hij]

/-- The two-wire nonidentity-Pauli fault of probability p equals the mixture
whose flagged branch performs two Bell swaps. -/
theorem flagged_gate [DecidableEq E] [Fintype E] (p : ℝ)
    (ρ : Mat (Config (Fin 2) × E)) :
    pauliFaults p ρ =
      (1 - (↑(16*p/15:ℝ) : ℂ)) • ρ +
        (↑(16*p/15:ℝ) : ℂ) • discard (freshSwap ρ) := by
  rw [swap_reset,pauli_replacement,Fintype.card_fin,(one_two_rates p).2]

end
end Paper.NewResources
