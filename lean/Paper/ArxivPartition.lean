import Paper.ArxivPlanarMark
import Paper.ArxivPatternBase
import Paper.ShellJointRecordProjection

/-!
# SM S3, partition by the two local masks

Only cells in the closed neighborhoods of the prescribed centers are tested.
The identity holds for each pair of supports before any determinant,
absolute value or expectation. Both the empty prescription and overlapping
neighborhoods are included.
-/

set_option autoImplicit false
namespace Paper.ArxivJoint
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid
open Paper.ArxivBoundaryMark (defects Dense Sparse Mixed hits)
open scoped Classical
noncomputable section

variable {L d K n : ℕ} {M : Finset (Site L)} {U W : Labels} {v : Point}

def region (n K : ℕ) (W : Labels) : Labels :=
  W.biUnion (nhbdCells n K)

theorem neighborhood_sub (n K : ℕ) (hv : v ∈ W) :
    nhbdCells n K v ⊆ region n K W :=
  fun _ hx => mem_biUnion.mpr ⟨v,hv,hx⟩

theorem region_card (n K : ℕ) (W : Labels) :
    (region n K W).card ≤ 9 * K^2 * W.card := by
  calc
    _ ≤ ∑ v ∈ W, (nhbdCells n K v).card := card_biUnion_le
    _ ≤ ∑ _ ∈ W, 9 * K^2 := sum_le_sum fun v _ => nhbdCells_card_le n K v
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

/-- Membership in the defect set is local even when the center is empty. -/
theorem restrict_defect (hU : nhbdCells n K v ⊆ U) (A B : Labels) :
    v ∈ defects n K (A ∩ U) (B ∩ U) ↔ v ∈ defects n K A B := by
  have he (u : Point) (hu : u ∈ grid n) (ht : touch v u) :
      hits K (A ∩ U) (B ∩ U) u = hits K A B u := by
    have hs : blockCells K u ⊆ U :=
      fun _ hx => hU (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,ht⟩,hx⟩)
    unfold hits
    rw [←union_inter_distrib_right,inter_assoc,inter_eq_right.mpr hs]
  have hd (u : Point) (hu : u ∈ grid n) (ht : touch v u) :
      Dense K (A ∩ U) (B ∩ U) u ↔ Dense K A B u := by
    unfold ArxivBoundaryMark.Dense
    rw [he u hu ht]
  rw [defects,defects,mem_filter,mem_filter]
  refine and_congr_right fun hv => ?_
  have ht : touch v v := by unfold touch; omega
  rw [he v hv ht,Sparse,Sparse,hd v hv ht]
  apply or_congr_left
  unfold Mixed Sparse
  exact and_congr (exists_congr fun u => and_congr_right fun hu =>
    and_congr_right fun ht' => hd u hu ht') (exists_congr fun u =>
    and_congr_right fun hu => and_congr_right fun ht' => not_congr (hd u hu ht'))

def patterns (n K : ℕ) (W U : Labels) : Finset (Labels × Labels) :=
  (U.powerset ×ˢ U.powerset).filter fun t => W ⊆ defects n K t.1 t.2

theorem patterns_card (n K : ℕ) (W U : Labels) :
    (patterns n K W U).card ≤ 4^U.card := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product,card_powerset,←mul_pow]
  exact le_rfl

def mask (d K : ℕ) (U : Labels) (p : SupportPair ↥M) : Labels × Labels :=
  (ArxivPattern.cells d K U p.1, ArxivPattern.cells d K U p.2)

theorem prescribed_iff (d K : ℕ) (W : Labels) (p : SupportPair ↥M) :
    let n := ReviewSlide.count L d K
    let V := region n K W
    mask d K V p ∈ patterns n K W V ↔ W ⊆ ArxivPlanar.marks d K (occupied p) := by
  intro n V
  rw [patterns,mem_filter,ArxivPlanar.marks_pair]
  have hp : mask d K V p ∈ V.powerset ×ˢ V.powerset := mem_product.mpr
    ⟨mem_powerset.mpr (ArxivPattern.cells_subset _ _ _ _),
     mem_powerset.mpr (ArxivPattern.cells_subset _ _ _ _)⟩
  rw [and_iff_right hp,Finset.subset_iff,Finset.subset_iff]
  exact forall_congr' fun _ => forall_congr' fun hv =>
    restrict_defect (neighborhood_sub n K hv)
      (ArxivPlanar.cells d K p.1) (ArxivPlanar.cells d K p.2)

def prescribed (d K : ℕ) (W : Labels) (p : SupportPair ↥M) : ℝ :=
  ∏ v ∈ W, ShellJoint.flag (v ∈ ArxivPlanar.marks d K (occupied p))

theorem prescribed_mark (d K : ℕ) (W : Labels) (p : SupportPair ↥M) :
    prescribed d K W p = mark W (ArxivPlanar.marks d K (occupied p)) := by
  rw [prescribed,←ShellJoint.flag_all,ShellJoint.flag,mark,←Finset.subset_iff]
  split <;> simp_all

/-- SM 1235–1241. The unique pattern on the tested cells is counted once. -/
theorem partition (d K : ℕ) (W : Labels) (p : SupportPair ↥M) :
    let n := ReviewSlide.count L d K
    let V := region n K W
    prescribed d K W p =
      ∑ t ∈ patterns n K W V, if mask d K V p = t then (1:ℝ) else 0 := by
  intro n V
  rw [prescribed_mark,mark,sum_ite_eq,if_congr (prescribed_iff d K W p) rfl rfl]

end
end Paper.ArxivJoint
