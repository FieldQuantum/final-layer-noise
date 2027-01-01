import Paper.ShellCutDensity
import Paper.ReviewSlideWordParts

/-!
# Signed Pauli and swap tensors for the rectangular cut in S11

A box contains its own active wires and idle register. The unused auxiliary
register is acted upon by the identity. We multiply the matrix entries of
the local operators in that basis, then identify the result on the original
cut register. The basis regrouping never moves an idle index between copies.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset Matrix FinalLayer Paper.ShellCut Paper.ReviewSlide.Words
open scoped Classical Kronecker ComplexOrder Matrix.L2OpNorm
noncomputable section

variable {r : ℕ} {V : Type} [Fintype V] (tag : V → Fin r)

/-- Regroup a configuration by its rectangle. Empty fibers contribute one configuration. -/
def configs : Config V ≃ (∀ i, Config ↥(region tag i)) where
  toFun x _ v := x v.1
  invFun x v := x (tag v) ⟨v, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  left_inv _ := rfl
  right_inv x := by
    funext i v
    obtain ⟨v,hv⟩ := v
    have h := (mem_filter.mp hv).2
    subst i
    rfl

variable {B E : Type} {I : Fin r → Type} (β : B ≃ (∀ i, I i) × E)

/-- One local register for each rectangle, plus all spectator indices. -/
def regroup : Register V B ≃ (∀ i, Register ↥(region tag i) (I i)) × E where
  toFun x := (fun i => (configs tag x.1 i, (β x.2).1 i), (β x.2).2)
  invFun y := ((configs tag).symm (fun i => (y.1 i).1), β.symm (fun i => (y.1 i).2, y.2))
  left_inv x := Prod.ext ((configs tag).symm_apply_apply x.1) (β.symm_apply_apply x.2)
  right_inv y := by
    simp only [Equiv.apply_symm_apply]

def slot (i : Fin r) (u : Register V B) : Register ↥(region tag i) (I i) :=
  (regroup tag β u).1 i

def pairSlot (i : Fin r) (u : Register V B × Register V B) :=
  (slot tag β i u.1, slot tag β i u.2)

def spectator (u : Register V B × Register V B) := ((β u.1.2).2, (β u.2.2).2)

theorem pair_eq (v u : Register V B × Register V B) :
    v = u ↔ spectator β v = spectator β u ∧ ∀ i, pairSlot tag β i v = pairSlot tag β i u := by
  refine ⟨fun h => by rw [h]; exact ⟨rfl,fun _ => rfl⟩,?_⟩
  rintro ⟨he,hi⟩
  exact Prod.ext
    ((regroup tag β).injective (Prod.ext (funext fun i => (Prod.mk.inj (hi i)).1)
      (Prod.mk.inj he).1))
    ((regroup tag β).injective (Prod.ext (funext fun i => (Prod.mk.inj (hi i)).2)
      (Prod.mk.inj he).2))

def boxWord (i : Fin r) (p : Part tag i) : Word ↥(region tag i) := fun v => p.val v.1

theorem string_product (q : ∀ i, Part tag i) (x y : Config V) :
    (∏ i, stringEntry (boxWord tag i (q i)) (configs tag x i) (configs tag y i)) =
    stringEntry (joinWord tag q) x y := by
  unfold stringEntry
  conv_rhs => rw [← Finset.prod_fiberwise _ tag]
  refine prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← prod_coe_sort]
  refine prod_congr rfl fun v _ => ?_
  obtain ⟨v,hv⟩ := v
  have hv : tag v = i := (mem_filter.mp hv).2
  subst i
  rfl

variable [DecidableEq E] [∀ i, DecidableEq (I i)]

/-- Matrix entries of the rectangular tensor product of signed Paulis, tensored
with the identity on the spectator register. -/
def tensorPauli (q : ∀ i, Part tag i) (z : ∀ i, I i → ℝ) : Mat (Register V B) :=
  of fun u v => if (β v.2).2 = (β u.2).2 then
    ∏ i, jointPauli (boxWord tag i (q i)) (z i) (slot tag β i u) (slot tag β i v) else 0

def signs (z : ∀ i, I i → ℝ) (b : B) : ℝ := ∏ i, z i ((β b).1 i)

omit [DecidableEq E] [∀ i, DecidableEq (I i)] in
theorem signs_abs {z : ∀ i, I i → ℝ} (hz : ∀ i b, |z i b| = 1) (b : B) :
    |signs β z b| = 1 := by
  rw [signs,abs_prod]
  exact prod_eq_one fun i _ => hz i _

variable [DecidableEq B]

theorem tensorPauli_eq (q : ∀ i, Part tag i) (z : ∀ i, I i → ℝ) :
    tensorPauli tag β q z = jointPauli (joinWord tag q) (signs β z) := by
  ext u v
  have hb : v.2 = u.2 ↔ (β v.2).2 = (β u.2).2 ∧ ∀ i, (β v.2).1 i = (β u.2).1 i :=
    ⟨fun h => by rw [h]; exact ⟨rfl, fun _ => rfl⟩,
      fun h => β.injective (Prod.ext (funext h.2) h.1)⟩
  simp only [tensorPauli,jointPauli,of_apply,slot,regroup,Equiv.coe_fn_mk,
    Fintype.prod_ite_zero,prod_mul_distrib,string_product,← Complex.ofReal_prod,signs]
  rw [← ite_and]
  exact if_congr hb.symm rfl rfl

theorem tensorPauli_hermitian (q : ∀ i, Part tag i) (z : ∀ i, I i → ℝ) :
    (tensorPauli tag β q z).IsHermitian := by
  rw [tensorPauli_eq]
  exact jointPauli_hermitian _ _

variable [DecidableEq V]

def boxLabel (i : Fin r) (H : Piece tag i) : Finset ↥(region tag i) :=
  univ.filter fun v => v.1 ∈ H.val

omit [DecidableEq E] [∀ i, DecidableEq (I i)] [DecidableEq B] in
theorem member_box (H : ∀ i, Piece tag i) (i : Fin r) (v : ↥(region tag i)) :
    v ∈ boxLabel tag i (H i) ↔ v.1 ∈ assemble tag H := by
  have h : v.1 ∈ (H i).val ↔ v.1 ∈ (sectionOf tag (assemble tag H) i).val := by
    rw [section_assemble]
  simp only [boxLabel,mem_filter,mem_univ,true_and,h,sectionOf,(mem_filter.mp v.2).2,and_true]

omit [DecidableEq E] [∀ i, DecidableEq (I i)] [DecidableEq B] in
theorem exchange_slot (H : ∀ i, Piece tag i) (i : Fin r) (u : Register V B × Register V B) :
    pairSlot tag β i (jointExchange (assemble tag H) u) =
      jointExchange (boxLabel tag i (H i)) (pairSlot tag β i u) := by
  have h (x y : Config V) :
      configs tag (patched (assemble tag H) x y) i =
        patched (boxLabel tag i (H i)) (configs tag x i) (configs tag y i) := by
    funext v
    simp only [patched,member_box,configs,Equiv.coe_fn_mk]
  exact Prod.ext (Prod.ext (h _ _) rfl) (Prod.ext (h _ _) rfl)

/-- The two-copy tensor has a partial swap in each active register and the
same idle sign in each copy of the corresponding idle register. -/
def tensorSwap (H : ∀ i, Piece tag i) (z : ∀ i, I i → ℝ) :
    Mat (Register V B × Register V B) :=
  of fun u v => if spectator β v = spectator β u then
    ∏ i, jointSwap (boxLabel tag i (H i)) (z i) (pairSlot tag β i u) (pairSlot tag β i v) else 0

theorem tensorSwap_eq (H : ∀ i, Piece tag i) (z : ∀ i, I i → ℝ) :
    tensorSwap tag β H z = jointSwap (assemble tag H) (signs β z) := by
  ext u v
  have he : v = jointExchange (assemble tag H) u ↔
      spectator β v = spectator β u ∧ ∀ i, pairSlot tag β i v =
        jointExchange (boxLabel tag i (H i)) (pairSlot tag β i u) := by
    rw [pair_eq tag β]
    simp_rw [exchange_slot]
    rfl
  simp only [tensorSwap,jointSwap,of_apply,Fintype.prod_ite_zero,← Complex.ofReal_prod,
    prod_mul_distrib,← ite_and,← he,signs]
  rfl

theorem tensor_expansion (H : ∀ i, Piece tag i) (z : ∀ i, I i → ℝ) :
    (∑ q : ∀ i, Part tag i, ((∏ i, swapCoeff (H i).val (q i).val : ℝ) : ℂ) •
      (tensorPauli tag β q z ⊗ₖ tensorPauli tag β q z)) = tensorSwap tag β H z := by
  rw [tensorSwap_eq,← jointSwap_expansion]
  refine Fintype.sum_equiv (equivalence tag).symm _ _ fun q => ?_
  change _ = (swapCoeff (assemble tag H) (joinWord tag q) : ℂ) •
    (jointPauli (joinWord tag q) (signs β z) ⊗ₖ jointPauli (joinWord tag q) (signs β z))
  rw [Paper.ReviewSlide.Words.split_swap,section_assemble,split_join,tensorPauli_eq]

variable [Fintype B]

theorem tensorSwap_norm [Nonempty B] (H : ∀ i, Piece tag i) {z : ∀ i, I i → ℝ}
    (hz : ∀ i b, |z i b| = 1) : ‖tensorSwap tag β H z‖ = 1 := by
  rw [tensorSwap_eq]
  exact jointSwap_norm _ (signs_abs β hz)

end
end Paper.RouteSwapTensor
