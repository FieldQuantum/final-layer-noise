import Paper.ArxivBoxShell
import Paper.RouteBondDefs

/-!
# Cell and block counts in the two S3 figures

The point lists below are the cell coordinates in SM-block-figures.tex.
Panel b is translated one block in each coordinate so all four sides
are artificial. Panel c is translated vertically by one block, leaving
the left edge on the physical frame. We evaluate the same artificial-side
and clipped-square definitions as in the two rectangle arguments.
-/

set_option autoImplicit false
namespace Paper.NewPlanar.Figures
open Finset FinalLayer Paper.CoarseGrid
open Paper.ArxivBoundaryMark (Sparse)
open Paper.ArxivBox.Sparse (square hits sides)
noncomputable section

/-- Coordinates are counted once, even at a corner. The first lower
side in the clipped example has coordinate zero and therefore disappears. -/
private theorem boundary (A : Labels) (M l h b t : ℕ) (hh : h+1 < M)
    (hb : 0 < b) (ht : t+1 < M) :
    A ∩ artificialCells M (Icc l h ×ˢ Icc b t) =
      A.filter fun p => (l ≤ p.1 ∧ p.1 ≤ h) ∧ (b ≤ p.2 ∧ p.2 ≤ t) ∧
        ((0 < l ∧ p.1 = l) ∨ p.1 = h ∨ p.2 = b ∨ p.2 = t) := by
  classical
  ext p
  rw [mem_inter,mem_filter,artificialCells,mem_filter]
  refine and_congr_right fun _ => ?_
  simp only [mem_product, mem_Icc, mem_sdiff, grid_mem, FixedInterfaces.strictSide_iff]
  constructor
  · rintro ⟨hp,q,hq,hs⟩
    omega
  · rintro ⟨hx,hy,hs⟩
    refine ⟨⟨hx,hy⟩,?_⟩
    rcases hs with h | h | h | h
    · exact ⟨(l-1,p.2), by dsimp; omega, by dsimp; omega⟩
    · exact ⟨(p.1+1,p.2), by dsimp; omega, by dsimp; omega⟩
    · exact ⟨(p.1,b-1), by dsimp; omega, by dsimp; omega⟩
    · exact ⟨(p.1,p.2+1), by dsimp; omega, by dsimp; omega⟩

private theorem within (A : Labels) (l h b t : ℕ) :
    A ∩ (Icc l h ×ˢ Icc b t) =
      A.filter fun p => (l ≤ p.1 ∧ p.1 ≤ h) ∧ (b ≤ p.2 ∧ p.2 ≤ t) := by
  ext p
  simp only [mem_inter,mem_filter,mem_product,mem_Icc]

private theorem inside (A : Labels) (K : ℕ) (v : Point) :
    A ∩ blockCells K v =
      A.filter fun p => (v.1*K ≤ p.1 ∧ p.1 < (v.1+1)*K) ∧
        (v.2*K ≤ p.2 ∧ p.2 < (v.2+1)*K) := by
  ext p
  simp only [mem_inter,mem_filter,blockCells,mem_product,mem_Ico]

def blue : Labels :=
  {(0,2),(1,6),(1,10),(2,1),(2,3),(2,8),(3,4),(3,6),(4,9),(4,10),(5,1),(5,5),
   (5,7),(6,2),(6,9),(7,4),(7,8),(8,0),(8,3),(8,6),(9,9),(10,5),(11,7),(18,8)}

def green : Labels :=
  {(0,9),(1,2),(3,3),(4,2),(5,9),(7,6),(9,4),(10,2)}

def shift (A : Labels) : Labels := A.image (fun p => (p.1+12, p.2+12))

theorem mixed_panel :
    let A := shift blue
    let B := shift green
    let V := blockCells 12 (1,1) ∪ blockCells 12 (2,1)
    (A ∩ blockCells 12 (1,1)).card = 23 ∧
    (A ∩ blockCells 12 (2,1)).card = 1 ∧
    (B ∩ blockCells 12 (1,1)).card = 8 ∧
    ArxivBoundaryMark.Dense 12 A B (1,1) ∧ Sparse 12 A B (2,1) ∧
    (A ∩ V).card = 24 ∧ (A ∩ artificialCells 48 V).card = 2 := by
  intro A B V
  have rect : V = Icc 12 35 ×ˢ Icc 12 23 := by
    ext p
    simp only [V,mem_union,blockCells,mem_product,mem_Ico,mem_Icc]
    omega
  rw [rect,within,boundary _ _ _ _ _ _ (by decide) (by decide) (by decide)]
  unfold Sparse ArxivBoundaryMark.Dense ArxivBoundaryMark.hits
  simp only [inside]
  unfold A B
  decide +kernel

def clipped : Labels :=
  ({(6,17),(0,14),(18,17),(9,0),(23,21)} : Labels).image (fun p => (p.1,p.2+24))

theorem sparse_panel :
    hits 96 clipped (6,41) 16 = 3 ∧ hits 96 clipped (6,41) 17 = 5 ∧
    sides 96 clipped (6,41) 17 = 2 ∧
    (0,38) ∈ clipped ∩ square 96 (6,41) 16 ∧
    (0,38) ∉ artificialCells 96 (square 96 (6,41) 17) := by
  have hblue : (0,38) ∉ artificialCells 96 (square (96:ℕ) (6,41) 17) := by
    intro h
    have := ArxivBox.Sparse.side_distance h
    unfold natDist at this
    omega
  refine ⟨?_,?_,?_,?_,hblue⟩
  · rw [hits,square,within]
    decide +kernel
  · rw [hits,square,within]
    decide +kernel
  · rw [sides,square,boundary _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    decide +kernel
  · rw [mem_inter,square,mem_product,mem_Icc,mem_Icc]
    decide


def selected : Labels :=
  {(1,1),(1,6),(6,1),(6,6),(11,1),(11,6)}

def others : Labels :=
  {(0,3),(2,2),(3,4),(4,0),(4,6),(5,4),(7,3),(7,5),(8,0),(8,7),(9,2),(10,4),(12,7)}

theorem residue_panel :
    let W := selected ∪ others
    selected.card = 6 ∧ W.card = 19 ∧ W.card ≤ 25*selected.card ∧
    (W.filter fun p => residue 5 p = (1,1)) = selected ∧ separated 5 selected := by
  unfold separated
  decide +kernel


/-- The path side drawn in the ten-by-ten panel. The corner inset in
the next panel shows the first turn from (1,2) to (2,3). -/
def pathSide : Labels :=
  (grid 10).filter fun p => p.1 < 2 ∨ (p.1 = 2 ∧ 3 ≤ p.2 ∧ p.2 < 6)

def orange : Labels :=
  (grid 10).filter fun p =>
    (p.1 = 1 ∧ (p.2 < 3 ∨ 6 ≤ p.2)) ∨ (p.1 = 2 ∧ 3 ≤ p.2 ∧ p.2 < 6)

/-- The gray singleton is separated even for corner adjacency. The
orange blocks are exactly the boundary of the path side. -/
theorem boundary_panel :
    rim (grid 10) pathSide = orange ∧
    (∀ p ∈ pathSide, ¬ touch p (7,6)) ∧ (7,6) ∉ orange ∧
    ((1,2),(2,2)) ∈ RouteBond.cut 10 pathSide ∧
    ((2,3),(2,2)) ∈ RouteBond.cut 10 pathSide ∧
    touch (1,2) (2,3) ∧ ¬ side (1,2) (2,3) ∧ (1,0) ∈ orange := by
  refine ⟨?_,?_,?_⟩
  · ext p
    simp only [rim_mem, pathSide, orange, mem_filter, mem_sdiff, grid_mem, side, touch]
    constructor
    · rintro ⟨hp,q,hq,hs⟩
      omega
    · intro hp
      refine ⟨by omega, (p.1+1,p.2), ?_⟩
      dsimp
      omega
  · intro p hp
    simp only [pathSide, mem_filter, grid_mem] at hp
    unfold touch
    dsimp
    omega
  · norm_num [orange, RouteBond.cut, pathSide, grid_mem, side, touch]

end
end Paper.NewPlanar.Figures
