import Paper.CoarseGrid

/-!
# Two-copy block markings on the open grid

The arXiv supplementary material, lines 1097–1104 and 1253–1266,
tests density after taking the union of the two cell supports.
The neighborhood includes its center and is clipped to the finite grid.
A mixed neighborhood can mark an empty block. Only the second clause
of the marking requires the central block itself to be occupied.
-/
set_option autoImplicit false
namespace Paper.ArxivBoundaryMark
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid
open scoped Classical
noncomputable section

variable {n K L d : ℕ} {A B P : Labels} {v : Point}

def hits (K : ℕ) (A B : Labels) (v : Point) : ℕ :=
  ((A ∪ B) ∩ blockCells K v).card

def Dense (K : ℕ) (A B : Labels) (v : Point) : Prop :=
  K^2 ≤ 100 * hits K A B v

def Sparse (K : ℕ) (A B : Labels) (v : Point) : Prop :=
  ¬ Dense K A B v

def Mixed (n K : ℕ) (A B : Labels) (v : Point) : Prop :=
  (∃ u ∈ grid n, touch v u ∧ Dense K A B u) ∧
  (∃ u ∈ grid n, touch v u ∧ Sparse K A B u)

def occupied (n K : ℕ) (A B : Labels) : Labels :=
  (grid n).filter fun v => 0 < hits K A B v

def defects (n K : ℕ) (A B : Labels) : Labels :=
  (grid n).filter fun v => Mixed n K A B v ∨ (Sparse K A B v ∧ 0 < hits K A B v)

theorem occupied_sub (n K : ℕ) (A B : Labels) : occupied n K A B ⊆ grid n :=
  filter_subset _ _

theorem defects_sub (n K : ℕ) (A B : Labels) : defects n K A B ⊆ grid n :=
  filter_subset _ _

theorem occupied_iff :
    v ∈ occupied n K A B ↔ v ∈ grid n ∧ ∃ c ∈ blockCells K v, c ∈ A ∨ c ∈ B := by
  rw [occupied,mem_filter,hits,card_pos]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,(mem_inter.mp hc).2,mem_union.mp (mem_inter.mp hc).1⟩
  · rintro ⟨c,hc,hc'⟩
    exact ⟨c,mem_inter.mpr ⟨mem_union.mpr hc',hc⟩⟩

theorem empty_sparse (hk : 1 ≤ K) (hv : v ∈ grid n \ occupied n K A B) :
    Sparse K A B v := by
  obtain ⟨hg,he⟩ := mem_sdiff.mp hv
  have hz : hits K A B v = 0 := by
    by_contra h
    exact he (mem_filter.mpr ⟨hg,Nat.pos_of_ne_zero h⟩)
  unfold Sparse Dense
  rw [hz,Nat.mul_zero]
  exact not_le_of_gt (pow_pos hk 2)

/-- The boundary implication only uses positivity of the block side.
There is no lower bound on n and no separation requirement on holes. -/
theorem marked (hk : 1 ≤ K) (A B : Labels) :
    markedBoundary (grid n) (occupied n K A B) (defects n K A B) := by
  intro x hx y hy hxy
  obtain ⟨hg,hp⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hg,?_⟩
  by_cases hd : Dense K A B x
  · have hself : touch x x := by unfold touch; omega
    exact Or.inl ⟨⟨x,hg,hself,hd⟩,
      ⟨y,(mem_sdiff.mp hy).1,hxy.1,empty_sparse hk hy⟩⟩
  · exact Or.inr ⟨hd,hp⟩

theorem unread (hp : P ⊆ grid n)
    (he : ∀ p ∈ P, Disjoint (blockCells K p) (A ∪ B)) :
    P ⊆ grid n \ occupied n K A B := by
  intro p h
  refine mem_sdiff.mpr ⟨hp h,fun ho => ?_⟩
  obtain ⟨c,hc,hc'⟩ := (occupied_iff.mp ho).2
  exact disjoint_left.mp (he p h) hc (mem_union.mpr hc')

/-! The physical support uses a balanced partition into cells.
The following equalities use no shape approximation to that partition. -/

theorem cell_iff (hd : 1 ≤ d) (u v : Point) :
    u ∈ blockCells (K_of_d d) v ↔ cellBlock d u = v := by
  have hk := K_of_d_pos hd
  simp only [blockCells,mem_product,mem_Ico,← Nat.le_div_iff_mul_le hk,
    ← Nat.div_lt_iff_lt_mul hk,cellBlock,Prod.ext_iff]
  omega

theorem hits_sites (hd : 1 ≤ d) (S T : Finset (Site L)) (v : Point) :
    hits (K_of_d d) (occCells L d S) (occCells L d T) v =
      blockOccCount L d (S ∪ T) v := by
  unfold hits blockOccCount occCells
  rw [image_union]
  apply congrArg Finset.card
  ext u
  rw [mem_inter,cell_iff hd,mem_filter]

theorem occupied_sites (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (S T : Finset (Site L)) :
    occupied (N_of_Ld L d) (K_of_d d) (occCells L d S) (occCells L d T) =
      (S ∪ T).image (blockOf L d) := by
  ext v
  rw [occupied,mem_filter,hits_sites hd,blockOccCount_pos_iff]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact blockOf_in_grid hd hN x

theorem defects_sites (hd : 1 ≤ d) (S T : Finset (Site L)) :
    defects (N_of_Ld L d) (K_of_d d) (occCells L d S) (occCells L d T) =
      defectBlocks L d (S ∪ T) := by
  ext v
  simp only [defects,defectBlocks,mem_filter,Mixed,Sparse,Dense,isDenseCount,hits_sites hd]

theorem unread_sites {Λ S T : Finset (Site L)}
    (hp : P ⊆ grid (N_of_Ld L d)) (hun : ∀ x : ↥Λ, blockOf L d x.val ∉ P)
    (hS : S ⊆ Λ) (hT : T ⊆ Λ) :
    P ⊆ grid (N_of_Ld L d) \ (S ∪ T).image (blockOf L d) := by
  intro p h
  refine mem_sdiff.mpr ⟨hp h,fun ho => ?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ho
  exact hun ⟨x,union_subset hS hT hx⟩ h

end
end Paper.ArxivBoundaryMark
