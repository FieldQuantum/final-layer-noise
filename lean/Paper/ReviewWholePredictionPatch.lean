import Paper.ReviewWholePrediction
import Paper.EmpiricalPatchEstimate

/-!
# S9. Last-row prediction with arbitrary wire masks and patch circuits

Here the maps are concrete restrictions of bitstrings. In the three-way
split, F is the retained prefix, G is the retained suffix, D is the entire
last block including the discarded wires. All results allow F or G or
their overlap to be empty. The last step uses the physical row window and
the original circuit Born laws, with the same mask on both sides.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch.Prediction

open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.ObservableMean
open Split (Bits Parts cut layout early late)
noncomputable section

section Wires
variable {X : Type} [DecidableEq X] {T F G D : Finset X}

def wireView (F G D : Finset X) :
    View (X → Bool) (Bits (F \ G)) (Bits (F ∩ G)) (Bits D) (Bits (G \ F)) where
  first := Sampler.restrict (F \ G)
  middle := Sampler.restrict (F ∩ G)
  last := Sampler.restrict D
  keep := fun j => Sampler.restrict (G \ F) (pad D j)

private theorem keep_subset {S H : Finset X} (h : S ⊆ H) (x : X → Bool) :
    Sampler.restrict S (pad H (Sampler.restrict H x)) = Sampler.restrict S x := by
  funext i
  simp [Sampler.restrict,pad,h i.property]

theorem wire_read (h : F ∪ G = T) (hD : G \ F ⊆ D) (x : X → Bool) :
    read (wireView F G D) x = cut T F G (Sampler.restrict T x) := by
  have hF : F ⊆ T := h ▸ subset_union_left
  have hG : G ⊆ T := h ▸ subset_union_right
  dsimp only [read,wireView,cut]
  rw [keep_subset hD,keep_subset (inter_subset_left.trans hF),
    keep_subset (sdiff_subset.trans hG),keep_subset (sdiff_subset.trans hF)]

/-- The bypass test is exactly that no retained wire lies in the first
block or no retained wire lies in the last block. -/
theorem wire_erased (hD : G \ F ⊆ D) :
    erased (wireView F G D) ↔ F \ G = ∅ ∨ G \ F = ∅ := by
  constructor
  · rintro (h|h)
    · left
      by_contra hn
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
      have he := congrFun (h (fun _ => false) (fun _ => true)) ⟨i,hi⟩
      simp [wireView,Sampler.restrict] at he
    · right
      by_contra hn
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
      have he := congrFun (h (fun _ => false) (fun _ => true)) ⟨i,hi⟩
      simp [wireView,Sampler.restrict,pad,hD hi] at he
  · rintro (h|h)
    · left
      intro x y
      funext i
      exact (not_mem_empty i.val (h ▸ i.property)).elim
    · right
      intro x y
      funext i
      exact (not_mem_empty i.val (h ▸ i.property)).elim

variable [Fintype X] (P : (X → Bool) → ℝ)

theorem wire_exact (h : F ∪ G = T) (hD : G \ F ⊆ D) (z : Bits T) :
    exact (wireView F G D) P (cut T F G z) = marginalDist P T z := by
  rw [exact,marginalDist,marginalOn,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have he : read (wireView F G D) x = cut T F G z ↔ agreeOn T (pad T z) x := by
    rw [wire_read h hD,(Split.cut_inj h).eq_iff,agreeOn_pad_iff Subset.rfl,funext_iff]
    rfl
  simp only [he]

theorem wire_table (h : F ∪ G = T) (hD : G \ F ⊆ D) (y : Parts F G) :
    exact (wireView F G D) P y = Split.table P h y.1 y.2.1 y.2.2 := by
  have he := wire_exact P h hD (layout h y)
  rw [Split.cut_layout] at he
  exact he

theorem wire_block (h : F ∪ G = T) (hD : G \ F ⊆ D) (z : Bits T) :
    block (wireView F G D) P (cut T F G z) = blockLaw P F G (pad T z) := by
  obtain ⟨y,rfl⟩ := (layout h).surjective z
  rw [Split.cut_layout,block_cell,Split.block_cell]
  simp_rw [wire_table P h hD]

variable {P} (hp : ∀ x, 0 ≤ P x)
include hp

/-- A full input word and a fresh full last block implement the same
block law as marginalizing each missing output first. -/
theorem wire_driver (h : F ∪ G = T) (hD : G \ F ⊆ D) (z : Bits T) :
    driver (wireView F G D) P (cut T F G z) = blockLaw P F G (pad T z) := by
  rw [driver_eq_block _ hp,wire_block P h hD]

theorem wire_identity (h : F ∪ G = T) (hD : G \ F ⊆ D) (z : Bits T) :
    blockLaw P F G (pad T z) * ratio (wireView F G D) P (cut T F G z) =
      marginalDist P T z := by
  rw [← wire_driver hp h hD,ratio_identity _ hp,wire_exact P h hD]

end Wires

section Rows
variable {X : Type} [DecidableEq X] [Fintype X] {L : ℕ}
  (e : X ↪ Site L) (T : Finset X) (r w : ℕ)

/-- Includes erased as well as retained qubits. -/
def lastRow := univ.filter fun i => (e i).1.val = r+w+1

omit [Fintype X] in
theorem first_retained (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) :
    early e T r w \ late e T r = T.filter (fun i => (e i).1.val = r) := by
  ext i
  simp only [early,late,mem_sdiff,mem_filter]
  by_cases h : i ∈ T
  · simp only [h,true_and]
    have := (hRows i h).1
    omega
  · simp [h]

omit [Fintype X] in
theorem last_retained (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) :
    late e T r \ early e T r w = T.filter (fun i => (e i).1.val = r+w+1) := by
  ext i
  simp only [early,late,mem_sdiff,mem_filter]
  by_cases h : i ∈ T
  · simp only [h,true_and]
    have := (hRows i h).2
    omega
  · simp [h]

theorem last_cover (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) :
    late e T r \ early e T r w ⊆ lastRow e r w := by
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have ht := (mem_filter.mp hi).1
  have h₁ := (hRows i ht).2
  have h₂ : ¬ (e i).1.val ≤ r+w := fun h => hn (mem_filter.mpr ⟨ht,h⟩)
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem row_erased (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) :
    erased (wireView (early e T r w) (late e T r) (lastRow e r w)) ↔
      T.filter (fun i => (e i).1.val = r) = ∅ ∨
      T.filter (fun i => (e i).1.val = r+w+1) = ∅ := by
  rw [wire_erased (last_cover e T r w hRows),first_retained e T r w hRows,
    last_retained e T r w hRows]

def rowDriver (P : (X → Bool) → ℝ) (z : Bits T) :=
  driver (wireView (early e T r w) (late e T r) (lastRow e r w)) P
    (cut T (early e T r w) (late e T r) z)

def rowRatio (P : (X → Bool) → ℝ) (z : Bits T) :=
  ratio (wireView (early e T r w) (late e T r) (lastRow e r w)) P
    (cut T (early e T r w) (late e T r) z)

variable {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
  (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1)
include hp hs hRows

/-- Pointwise equality with the original product of sitewise window
conditionals, including zero prefixes. -/
theorem row_proposal : rowDriver e T r w P = proposal P e T w := by
  funext z
  exact (wire_driver hp (Split.cover e T r w) (last_cover e T r w hRows) z).trans
    (proposal_block hp hs e T r w hRows z).symm

theorem row_identity (z : Bits T) :
    proposal P e T w z * rowRatio e T r w P z = marginalDist P T z := by
  rw [proposal_block hp hs e T r w hRows]
  exact wire_identity hp (Split.cover e T r w) (last_cover e T r w hRows) z

end Rows
end
end Paper.Empirical.Patch.Prediction
