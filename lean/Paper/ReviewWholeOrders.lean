import Paper.ReviewWholeMobius
import Mathlib.Data.Fintype.Perm

/-! # SM S3, counting all orderings of an admissible component family -/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset Real
open scoped Classical
noncomputable section

variable {X : Type*} [DecidableEq X] {n : ℕ} {A : Finset X}

def orders (n : ℕ) (A : Finset X) : Finset (Fin n → X) :=
  univ.image fun e : Fin n ≃ ↥A => fun j => (e j).val

theorem order_image {p : Fin n → X} (hp : p ∈ orders n A) :
    univ.image p = A ∧ Function.Injective p := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hp
  refine ⟨?_,fun i j h => e.injective (Subtype.ext h)⟩
  ext x
  constructor
  · rintro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (e j).property
  · intro h
    exact mem_image.mpr ⟨e.symm ⟨x,h⟩,mem_univ _,by simp⟩

theorem orders_card (h : A.card = n) : (orders n A).card = Nat.factorial n := by
  let e : Fin n ≃ ↥A := Fintype.equivOfCardEq (by simp [h])
  unfold orders
  rw [card_image_of_injective,card_univ,Fintype.card_equiv e,Fintype.card_fin]
  intro p q he
  exact Equiv.ext fun j => Subtype.ext (congrFun he j)

theorem orders_mass (h : A.card = n) (w : X → ℝ) :
    (∑ p ∈ orders n A, ∏ j, w (p j)) = Nat.factorial n * ∏ a ∈ A, w a := by
  rw [← orders_card h,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun p hp => ?_
  have he := order_image hp
  rw [← he.1,prod_image he.2.injOn]

theorem ordered_bound (S : Finset X) (w : X → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (F : Finset (Finset X)) (hf : ∀ A ∈ F, A.card = n ∧ A ⊆ S) :
    (∑ A ∈ F, ∏ x ∈ A, w x) ≤ (∑ x ∈ S, w x)^n / (Nat.factorial n:ℝ) := by
  have hd : (F : Set (Finset X)).PairwiseDisjoint (orders n) := by
    intro A _ B _ hn
    exact disjoint_left.mpr fun p hp hq => hn ((order_image hp).1.symm.trans (order_image hq).1)
  have hs : F.biUnion (orders n) ⊆ Fintype.piFinset (fun _ : Fin n => S) := by
    intro p hp
    obtain ⟨A,ha,hp⟩ := mem_biUnion.mp hp
    refine Fintype.mem_piFinset.mpr fun j => (hf A ha).2 ?_
    rw [← (order_image hp).1]
    exact mem_image_of_mem p (mem_univ j)
  rw [le_div_iff₀ (by positivity),mul_comm,mul_sum,sum_pow']
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs ?_)
  · rw [sum_biUnion hd]
    exact sum_congr rfl fun A ha => (orders_mass (hf A ha).1 w).symm
  · exact fun p hp _ => prod_nonneg fun j _ => hw _ (Fintype.mem_piFinset.mp hp j)

theorem family_orders (S : Finset X) (w : X → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (F : Finset (Finset X)) (hf : ∀ A ∈ F, A.Nonempty ∧ A ⊆ S) :
    (∑ A ∈ F, ∏ x ∈ A, w x) ≤ exp (∑ x ∈ S, w x) - 1 := by
  have hm (A : Finset X) (ha : A ∈ F) : A.card - 1 ∈ range S.card := by
    have hu := card_le_card (hf A ha).2
    have hl := card_pos.mpr (hf A ha).1
    rw [mem_range]
    omega
  have h := positive_orders (∑ x ∈ S, w x)
  have hn := sum_nonneg hw
  have hs := h.summable.sum_le_tsum (range S.card) (fun _ _ => by positivity)
  rw [h.tsum_eq] at hs
  rw [← sum_fiberwise_of_maps_to (g := fun A => A.card - 1) hm]
  refine le_trans (sum_le_sum ?_) hs
  intro m _
  refine ordered_bound S w hw _ ?_
  intro A ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  have hl := card_pos.mpr (hf A ha).1
  exact ⟨by omega,(hf A ha).2⟩

end
end Paper.ReviewWhole
