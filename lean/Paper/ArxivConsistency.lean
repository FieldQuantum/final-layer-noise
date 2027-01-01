import Paper.ArxivDefect

/-!
# Comparing the two notions of a defect

At the fourth-root scale the masks coincide exactly with the site's
occupied-cell counts in CoarseGrid. They differ from the exposed-side
test even for a physical measured register. These checks concern unions
of Walsh supports and do not assume any particular circuit coefficients.
-/

set_option autoImplicit false
namespace Paper.ArxivConsistency
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid
open Paper.ArxivBoundaryMark (hits defects)
open Paper.ReviewSlide (siteCell block)
open scoped Classical
noncomputable section

variable {n L d K : ℕ} {M : Finset (Site L)}

/-- On the threshold a block is dense. Both copies hitting the same
cell count just once. -/
theorem dense_iff (K : ℕ) (A B : Labels) (v : Point) :
    ArxivBoundaryMark.Dense K A B v ↔
      (1/100:ℝ) * (K:ℝ)^2 ≤ (((A ∪ B) ∩ blockCells K v).card : ℝ) := by
  unfold ArxivBoundaryMark.Dense hits
  rw [one_div, inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 100)]
  norm_cast

theorem site_masks (hd : 1 ≤ d) (p : SupportPair ↥M) :
    ArxivPlanar.marks d (K_of_d d) (occupied p) =
      defectBlocks L d (p.1.image Subtype.val ∪ p.2.image Subtype.val) := by
  rw [ArxivPlanar.marks_pair,←ArxivBoundaryMark.defects_sites hd]
  simp only [occCells,image_image]
  rfl

private def corner (K : ℕ) (v : Point) : Point := (v.1*K,v.2*K)

private theorem corner_grid (hk : 1 ≤ K) {v : Point} (hv : v ∈ grid n) :
    corner K v ∈ grid (n*K) := by
  obtain ⟨hr,hc⟩ := grid_mem.mp hv
  exact grid_mem.mpr ⟨Nat.mul_lt_mul_of_pos_right hr hk, Nat.mul_lt_mul_of_pos_right hc hk⟩

private theorem corner_iff (hk : 1 ≤ K) {v w : Point} :
    corner K v ∈ blockCells K w ↔ v = w := by
  simp only [corner,blockCells,mem_product,mem_Ico,Nat.mul_lt_mul_right hk,
    Nat.mul_le_mul_right_iff hk,Prod.ext_iff]
  omega

private theorem one_cell (hk : 1 ≤ K) {v : Point} (hv : v ∈ grid n) :
    hits K ((grid n).image (corner K)) ∅ v = 1 := by
  have he : ((grid n).image (corner K) ∪ ∅) ∩ blockCells K v = {corner K v} := by
    rw [union_empty]
    ext c
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨ha,hb⟩
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      rw [(corner_iff hk).mp hb]
    · rintro rfl
      exact ⟨mem_image_of_mem _ hv,(corner_iff hk).mpr rfl⟩
  rw [hits,he,card_singleton]

/-- An actual measured subset has exactly one occupied cell in each
block. Thus all blocks are sparse defects while none has an empty
neighbor. This applies to arbitrarily large depth and grid size. -/
theorem differs_from_exposed (hd : 1 ≤ d) (hk : 11 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K) :
    let n := ReviewSlide.count L d K
    ∃ (M : Finset (Site L)) (S : Finset ↥M),
      ArxivPlanar.marks d K S = grid n ∧
      ReviewWhole.Variable.defects d K S = ∅ ∧
      ArxivPlanar.marks d K S ≠ ReviewWhole.Variable.defects d K S := by
  intro n
  have hk' : 1 ≤ K := by omega
  let U := (grid n).image (corner K)
  let M := univ.filter fun x : Site L => siteCell L d K x ∈ U
  let S : Finset ↥M := univ
  have he : ArxivPlanar.cells d K S = U := by
    ext c
    rw [ArxivPlanar.cells,mem_image]
    constructor
    · rintro ⟨x,_,rfl⟩
      exact (mem_filter.mp x.property).2
    · intro hc
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
      have hl := (ReviewSlide.cellSites_card_bounds hd hk' hn (corner_grid hk' hv)).1
      obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hl)
      have hx' := (mem_filter.mp hx).2
      exact ⟨⟨x,mem_filter.mpr ⟨mem_univ _,hx'.symm ▸ hc⟩⟩,mem_univ _,hx'⟩
  have ha : ReviewWhole.Variable.active d K S = grid n := by
    change ArxivPlanar.blocks d K S = grid n
    rw [← ArxivPlanar.occupied_cells hd hk' hn,he]
    exact filter_true_of_mem fun _ hv => by rw [one_cell hk' hv]; decide
  have hnew : ArxivPlanar.marks d K S = grid n := by
    rw [ArxivPlanar.marks,he]
    refine filter_true_of_mem fun v hv => Or.inr ?_
    unfold ArxivBoundaryMark.Sparse ArxivBoundaryMark.Dense
    rw [one_cell hk' hv]
    exact ⟨by nlinarith,by decide⟩
  have hold : ReviewWhole.Variable.defects d K S = ∅ := by
    rw [ReviewWhole.Variable.defects,ha]
    exact filter_false_of_mem fun _ _ h => by
      obtain ⟨u,hu,_,hnot⟩ := h
      exact hnot hu
  refine ⟨M,S,hnew,hold,?_⟩
  rw [hnew,hold]
  exact nonempty_iff_ne_empty.mp ⟨(0,0),grid_mem.mpr ⟨hn,hn⟩⟩


/-- A dense diagonal neighbor suffices even if the center is empty.
In a 2 × 2 grid there is no occupied side neighbor of this center. -/
theorem empty_center (K : ℕ) (hk : 1 ≤ K) :
    let A := blockCells K (1,1)
    hits K A ∅ (0,0) = 0 ∧ (0,0) ∈ defects 2 K A ∅ ∧
      (∀ v ∈ grid 2, side (0,0) v → hits K A ∅ v = 0) := by
  intro A
  have hz {v : Point} (h : v.1 = 0 ∨ v.2 = 0) : hits K A ∅ v = 0 := by
    rw [hits,union_empty,card_eq_zero,←disjoint_iff_inter_eq_empty]
    apply disjoint_left.mpr
    intro u h₁ h₂
    simp only [A,blockCells,mem_product,mem_Ico,one_mul] at h₁ h₂
    rcases h with h|h <;> simp only [h,zero_mul,zero_add,one_mul] at h₂ <;> omega
  have hd : ArxivBoundaryMark.Dense K A ∅ (1,1) := by
    rw [ArxivBoundaryMark.Dense,hits,union_empty,show A = blockCells K (1,1) from rfl,
      inter_self,blockCells_card]
    omega
  have he := hz (v := (0,0)) (Or.inl rfl)
  have hs : ArxivBoundaryMark.Sparse K A ∅ (0,0) := by
    unfold ArxivBoundaryMark.Sparse ArxivBoundaryMark.Dense
    rw [he,Nat.mul_zero]
    exact not_le_of_gt (pow_pos hk 2)
  have h₀ : (0,0) ∈ grid 2 := grid_mem.mpr ⟨by decide,by decide⟩
  refine ⟨he,mem_filter.mpr ⟨h₀,Or.inl ⟨⟨(1,1),grid_mem.mpr ⟨by decide,by decide⟩,
    by unfold touch; decide,hd⟩,⟨(0,0),h₀,by unfold touch; decide,hs⟩⟩⟩,?_⟩
  exact fun _ _ hv => hz (hv.2.imp Eq.symm Eq.symm)

end
end Paper.ArxivConsistency
