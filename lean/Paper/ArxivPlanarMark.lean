import Paper.ArxivBoundaryMark
import Paper.ReviewSlideGrid

/-!
# SM S3. From the two physical Walsh supports to marked blocks

For the exchange argument the input is a single set S, the union of the
two Walsh supports. The equality `marks_pair` checks that taking this
union first gives exactly the two-copy dense/sparse predicate. The block
width K is independent of d throughout this module.
-/

set_option autoImplicit false
namespace Paper.ArxivPlanar
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid
open Paper.ReviewSlide (block block_in_grid siteCell siteCell_in_grid)
open scoped Classical
noncomputable section

variable {L d K : ℕ} {M : Finset (Site L)} {P : Labels}

def cells (d K : ℕ) {M : Finset (Site L)} (S : Finset ↥M) : Labels :=
  S.image fun x => siteCell L d K x.val

def blocks (d K : ℕ) {M : Finset (Site L)} (S : Finset ↥M) : Labels :=
  S.image fun x => block L d K x.val

def marks (d K : ℕ) {M : Finset (Site L)} (S : Finset ↥M) : Labels :=
  ArxivBoundaryMark.defects (ReviewSlide.count L d K) K (cells d K S) ∅

theorem marks_sub (d K : ℕ) (S : Finset ↥M) :
    marks d K S ⊆ grid (ReviewSlide.count L d K) :=
  ArxivBoundaryMark.defects_sub _ _ _ _

theorem cells_pair (d K : ℕ) (p : SupportPair ↥M) :
    cells d K (occupied p) = cells d K p.1 ∪ cells d K p.2 := by
  rw [occupied,cells,image_union]
  rfl

theorem marks_pair (d K : ℕ) (p : SupportPair ↥M) :
    marks d K (occupied p) = ArxivBoundaryMark.defects (ReviewSlide.count L d K) K
      (cells d K p.1) (cells d K p.2) := by
  ext v
  simp only [mem_filter,marks,ArxivBoundaryMark.defects,ArxivBoundaryMark.Mixed,ArxivBoundaryMark.Sparse,
    ArxivBoundaryMark.Dense,ArxivBoundaryMark.hits,cells_pair,union_empty]

theorem blocks_sub (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (S : Finset ↥M) : blocks d K S ⊆ grid (ReviewSlide.count L d K) := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  exact block_in_grid hd hk hn x.val

theorem occupied_cells (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (S : Finset ↥M) :
    ArxivBoundaryMark.occupied (ReviewSlide.count L d K) K (cells d K S) ∅ = blocks d K S := by
  have hcell (x : Site L) (v : Point) : block L d K x = v ↔ siteCell L d K x ∈ blockCells K v :=
    LocalEstimateConcrete.cellBlock_eq_iff_mem_blockCells hk (siteCell_in_grid hd hk hn x)
  ext v
  rw [ArxivBoundaryMark.occupied_iff]
  constructor
  · rintro ⟨_,c,hc,hx|hx⟩
    · obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨x,hx',(hcell x.val v).mpr hc⟩
    · simp at hx
  · intro hv
    refine ⟨blocks_sub hd hk hn S hv,?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨_,(hcell x.val _).mp rfl,Or.inl (mem_image_of_mem _ hx)⟩

theorem blocks_pair (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (p : SupportPair ↥M) :
    blocks d K (occupied p) = ArxivBoundaryMark.occupied (ReviewSlide.count L d K) K
      (cells d K p.1) (cells d K p.2) := by
  rw [← occupied_cells hd hk hn]
  simp only [ArxivBoundaryMark.occupied,ArxivBoundaryMark.hits,cells_pair,union_empty]

/-- Every occupied block facing an empty side neighbor is marked.
The converse would exclude mixed neighborhoods centered at an empty block. -/
theorem marked (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (S : Finset ↥M) :
    markedBoundary (grid (ReviewSlide.count L d K)) (blocks d K S) (marks d K S) := by
  rw [← occupied_cells hd hk hn]
  exact ArxivBoundaryMark.marked hk _ _

theorem unread_blocks (hp : P ⊆ grid (ReviewSlide.count L d K))
    (hu : ∀ x : ↥M, block L d K x.val ∉ P) (S : Finset ↥M) :
    P ⊆ grid (ReviewSlide.count L d K) \ blocks d K S := by
  intro v hv
  refine mem_sdiff.mpr ⟨hp hv,fun h => ?_⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact hu x hv

end
end Paper.ArxivPlanar
