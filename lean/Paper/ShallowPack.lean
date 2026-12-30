import Paper.ShallowPackCore
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Finset.Max

/-!
# Packing disjoint backward cones in arbitrary matching schedules

The set of wires reached through one matching grows by at most a factor of
two, in either direction. For each output, following its cone to the input
and then forwards bounds the number of outputs with an overlapping cone.
These bounds hold conditionally on each schedule, before averaging gates.
-/

set_option autoImplicit false
namespace Paper.ShallowPack

open Finset Paper.AllToAll
noncomputable section

variable {V : Type} [LinearOrder V]

theorem step_disjoint_iff (e : V × V) (S T : Finset V) :
    Disjoint (step e S) T ↔ Disjoint S (step e T) := by
  unfold step
  split_ifs <;> simp only [disjoint_insert_left, disjoint_insert_right] <;> tauto

/-- Following gates in reverse order exchanges ancestor and descendant tests. -/
theorem backward_disjoint_iff (es : List (V × V)) (S T : Finset V) :
    Disjoint (backward es S) T ↔ Disjoint S (backward es.reverse T) := by
  induction es generalizing T with
  | nil => rfl
  | cons e es ih =>
    rw [backward, step_disjoint_iff, ih, List.reverse_cons, backward_append]
    rfl

variable [Fintype V] {d : ℕ}

/-- Serialization within a layer cannot enlarge a cone beyond the two
endpoints of the unique matching edge through each original wire. -/
theorem matching_card (M : Layer V) (es : List (V × V))
    (he : ∀ e ∈ es, e ∈ M.val) (S : Finset V) :
    (backward es S).card ≤ 2 * S.card := by
  have hM := layer_perfect M
  choose f hf ht using fun x : V => hM.covers x (mem_univ _)
  let pair (x : V) : Finset V := {(f x).1, (f x).2}
  let A := S.biUnion pair
  have hpair (x y : V) : y ∈ pair x ↔ touches (f x) y := by simp [pair, touches]
  have hclosed (e : V × V) (hem : e ∈ M.val) (x : V) (hx : x ∈ A) (het : touches e x) :
      e.1 ∈ A ∧ e.2 ∈ A := by
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
    have heq := hM.unique x e (f y) hem (hf y) het ((hpair y x).mp hxy)
    rw [heq]
    exact ⟨mem_biUnion.mpr ⟨y,hy,(hpair _ _).mpr (Or.inl rfl)⟩,
      mem_biUnion.mpr ⟨y,hy,(hpair _ _).mpr (Or.inr rfl)⟩⟩
  have hsub : backward es S ⊆ A := by
    induction es with
    | nil =>
      intro x hx
      exact mem_biUnion.mpr ⟨x,hx,(hpair _ _).mpr (ht x)⟩
    | cons e es ih =>
      have hs := ih (fun a ha => he a (List.mem_cons_of_mem _ ha))
      have hc := hclosed e (he e List.mem_cons_self)
      rw [backward, step]
      split
      next h =>
        have hb : e.1 ∈ A ∧ e.2 ∈ A :=
          h.elim (fun ha => hc e.1 (hs ha) (Or.inl rfl))
            (fun ha => hc e.2 (hs ha) (Or.inr rfl))
        exact insert_subset hb.1 (insert_subset hb.2 hs)
      next => exact hs
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ S, 2 := by
      refine sum_le_sum fun x _ => ?_
      exact (card_insert_le _ _).trans (by rw [card_singleton])
    _ = 2 * S.card := by simp [Nat.mul_comm]

/-- Fan-in at depth d, for an arbitrary output set. -/
theorem backward_card (σ : Schedule V d) (S : Finset V) :
    (backward (edges σ) S).card ≤ 2 ^ d * S.card := by
  induction d with
  | zero => simp [edges_zero, backward]
  | succ d ih =>
    rw [edges_succ, backward_append]
    refine (matching_card (σ 0) _ (fun _ h => mem_toList.mp h) _).trans ?_
    rw [pow_succ', Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih _)

/-- Fan-out at depth d, by traversing the very same schedule forwards. -/
theorem forward_card (σ : Schedule V d) (S : Finset V) :
    (backward (edges σ).reverse S).card ≤ 2 ^ d * S.card := by
  induction d generalizing S with
  | zero => simp [edges_zero, backward]
  | succ d ih =>
    rw [edges_succ, List.reverse_append, backward_append]
    refine (ih _ _).trans ?_
    rw [pow_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (matching_card (σ 0) _
      (fun _ h => mem_toList.mp (List.mem_reverse.mp h)) _)

theorem cone_card (σ : Schedule V d) (x : V) : (C σ x).card ≤ 2 ^ d := by
  simpa only [C, card_singleton, Nat.mul_one] using backward_card σ {x}

theorem descendants_eq (σ : Schedule V d) (y : V) :
    (univ.filter fun x => y ∈ C σ x) = backward (edges σ).reverse {y} := by
  ext x
  simp only [mem_filter, mem_univ, true_and, C]
  have h := backward_disjoint_iff (edges σ) {x} {y}
  rw [disjoint_singleton_left, disjoint_singleton_right] at h
  exact not_iff_not.mp h

theorem descendants_card (σ : Schedule V d) (y : V) :
    (univ.filter fun x => y ∈ C σ x).card ≤ 2 ^ d := by
  rw [descendants_eq]
  simpa only [card_singleton, Nat.mul_one] using forward_card σ {y}

/-- All outputs whose cones intersect the cone of x, including x. -/
def conflicts (σ : Schedule V d) (x : V) : Finset V :=
  backward (edges σ).reverse (C σ x)

theorem outside_conflicts_iff (σ : Schedule V d) (x y : V) :
    y ∉ conflicts σ x ↔ Disjoint (C σ y) (C σ x) := by
  rw [conflicts, ← disjoint_singleton_left, ← backward_disjoint_iff]
  rfl

theorem conflicts_card (σ : Schedule V d) (x : V) :
    (conflicts σ x).card ≤ 4 ^ d := by
  calc
    _ ≤ 2 ^ d * (C σ x).card := forward_card σ _
    _ ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_left _ (cone_card σ x)
    _ = 4 ^ d := by rw [← mul_pow]; rfl

/-- A maximum disjoint family covers every output by its conflict sets.
This yields at least ⌈n / 4^d⌉ outputs even for adversarial schedules. -/
theorem packing (σ : Schedule V d) :
    ∃ P : Finset V, (↑P : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y)) ∧
      Fintype.card V ≤ P.card * 4 ^ d := by
  classical
  let good (P : Finset V) := (↑P : Set V).Pairwise (fun x y => Disjoint (C σ x) (C σ y))
  let F := (univ : Finset (Finset V)).filter good
  have hF : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [good]⟩⟩
  obtain ⟨P,hP,hmax⟩ := exists_max_image F card hF
  have hp := (mem_filter.mp hP).2
  refine ⟨P,hp,?_⟩
  have hcov : univ ⊆ P.biUnion (conflicts σ) := by
    intro y _
    by_contra hy
    have hd (x : V) (hx : x ∈ P) : Disjoint (C σ y) (C σ x) :=
      (outside_conflicts_iff σ x y).mp (fun h => hy (mem_biUnion.mpr ⟨x,hx,h⟩))
    have hn : y ∉ P := fun h => disjoint_left.mp (hd y h) (self_mem_C σ y) (self_mem_C σ y)
    have hnew : insert y P ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      unfold good
      rw [coe_insert]
      exact Set.pairwise_insert.mpr ⟨hp, fun x hx _ => ⟨hd x hx,(hd x hx).symm⟩⟩
    have h := hmax _ hnew
    rw [card_insert_of_not_mem hn] at h
    omega
  rw [← card_univ]
  refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (fun x _ => conflicts_card σ x)).trans_eq
    (by rw [sum_const, smul_eq_mul])

end
end Paper.ShallowPack
