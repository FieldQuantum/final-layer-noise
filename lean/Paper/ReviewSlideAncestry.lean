import Paper.ReviewSlideDisagreements

/-!
# Disagreements from finite propagation at any early time in the physical tiling
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

namespace Enlarged

theorem interior_axis {L M d a b p q i : ℕ}
    (hd : 1 ≤ d) (hw : 20*d ≤ L/M) (hi : i ∈ Icc a b)
    (_hM : b < M) (ha : i = a → a = 0) (hb : i = b → b+1 = M)
    (hp : p < L) (hq : axisStart L M i ≤ q ∧ q ≤ axisStart L M (i+1)-1)
    (hdist : natDist p q ≤ 2*d) :
    p ∈ window L M d a b i := by
  rw [window_iff hd hw]
  have hi' := mem_Icc.mp hi
  have hg := width hw i
  unfold natDist at hdist
  refine ⟨?_,q,mem_Ico.mpr ⟨hq.1, by omega⟩,hdist⟩
  unfold coreAxis innerX0 innerX1
  apply mem_Icc.mpr
  constructor
  · split_ifs with hx
    · have hi₀ : a+1 ≤ i := by
        by_contra hn
        have he := ha (by omega)
        rw [he,axisStart_zero] at hx
        omega
      have h₀ := axisStart_mono (L := L) (M := M) hi₀
      have h₁ := width hw a
      omega
    · exact Nat.zero_le _
  · split_ifs with hx
    · have hi₁ : i+1 ≤ b := by
        by_contra hn
        have he := hb (by omega)
        rw [he,axisStart_end (by omega : 0 < M)] at hx
        omega
      have h₀ := axisStart_mono (L := L) (M := M) hi₁
      have h₁ := width hw b
      omega
    · omega

theorem interior_indices {r₀ r₁ c₀ c₁ M : ℕ} {u : Point}
    (hr : r₁ < M) (hc : c₁ < M)
    (hu : u ∈ Icc r₀ r₁ ×ˢ Icc c₀ c₁)
    (hn : u ∉ artificialCells M (Icc r₀ r₁ ×ˢ Icc c₀ c₁)) :
    (u.1 = r₀ → r₀ = 0) ∧ (u.1 = r₁ → r₁+1 = M) ∧
    (u.2 = c₀ → c₀ = 0) ∧ (u.2 = c₁ → c₁+1 = M) := by
  have hx := mem_Icc.mp (mem_product.mp hu).1
  have hy := mem_Icc.mp (mem_product.mp hu).2
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    by_contra hz
    apply hn
    refine mem_filter.mpr ⟨hu,(r₀-1,u.2),mem_sdiff.mpr
      ⟨grid_mem.mpr ⟨by omega,by omega⟩,by simp [mem_product, mem_Icc]; omega⟩,?_⟩
    rw [strictSide_iff]
    exact Or.inl ⟨Or.inr (by omega),rfl⟩
  · intro he
    by_contra hz
    apply hn
    refine mem_filter.mpr ⟨hu,(r₁+1,u.2),mem_sdiff.mpr
      ⟨grid_mem.mpr ⟨by omega,by omega⟩,by simp [mem_product, mem_Icc]⟩,?_⟩
    rw [strictSide_iff]
    exact Or.inl ⟨Or.inl (by omega),rfl⟩
  · intro he
    by_contra hz
    apply hn
    refine mem_filter.mpr ⟨hu,(u.1,c₀-1),mem_sdiff.mpr
      ⟨grid_mem.mpr ⟨by omega,by omega⟩,by simp [mem_product, mem_Icc]; omega⟩,?_⟩
    rw [strictSide_iff]
    exact Or.inr ⟨rfl,Or.inr (by omega)⟩
  · intro he
    by_contra hz
    apply hn
    refine mem_filter.mpr ⟨hu,(u.1,c₁+1),mem_sdiff.mpr
      ⟨grid_mem.mpr ⟨by omega,by omega⟩,by simp [mem_product, mem_Icc]⟩,?_⟩
    rw [strictSide_iff]
    exact Or.inr ⟨rfl,Or.inl (by omega)⟩

end Enlarged

namespace Box
open Enlarged Enlarged.Rectangle

variable {L d K : ℕ} (B : Box L d K)

def enlarged (u : Point) := Q L (count L d K*K) d B.row B.lastRow B.col B.lastCol u

def activeCore := core L (count L d K*K) d B.row B.lastRow B.col B.lastCol

theorem occupied_witness (h : Regime L d K) {u : Point} (hu : u ∈ B.occupied \ B.art)
    {x y : Site L} (hx : x ∈ cellSites L d K u) (hdist : gridDist x y ≤ 2*d) :
    siteToPoint y ∈ B.enlarged u := by
  have hd : 1 ≤ d := le_trans (by decide) h.hd
  have hw := (cell_width_bounds hd h.hK h.hN).1
  have hm := B.sub (mem_sdiff.mp hu).1
  have ⟨h₁,h₂,h₃,h₄⟩ := interior_indices B.hrM B.hcM hm (mem_sdiff.mp hu).2
  rw [cellSites_eq_boxSites hd h.hK h.hN u] at hx
  have ha := (mem_filter.mp hx).2
  rw [gridDist_eq_natDist] at hdist
  unfold natDist at hdist
  exact mem_product.mpr
    ⟨interior_axis (p := y.1.val) (q := x.1.val) hd hw (mem_product.mp hm).1 B.hrM h₁ h₂ y.1.2
      ⟨ha.1,ha.2.1⟩ (by unfold natDist; omega),
    interior_axis (p := y.2.val) (q := x.2.val) hd hw (mem_product.mp hm).2 B.hcM h₃ h₄ y.2.2
      ⟨ha.2.2.1,ha.2.2.2⟩ (by unfold natDist; omega)⟩

theorem empty_witness (h : Regime L d K) {u : Point} (hu : u ∈ B.cells \ B.occupied)
    {S : Labels} (hs : ∀ y ∈ S, ∃ a ∈ B.allowed.image siteToPoint, ptDist a y ≤ d) :
    cellCenter L d K u ∈ B.enlarged u ∧ cellCenter L d K u ∉ S := by
  have hd : 1 ≤ d := le_trans (by decide) h.hd
  have hw := (cell_width_bounds hd h.hK h.hN).1
  have hm := mem_product.mp (show u ∈ Icc B.row B.lastRow ×ˢ Icc B.col B.lastCol
    from (mem_sdiff.mp hu).1)
  refine ⟨mem_product.mpr ⟨center_mem hd hw hm.1,center_mem hd hw hm.2⟩,?_⟩
  intro hmem
  obtain ⟨a,ha,hdis⟩ := hs _ hmem
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,hcell⟩ := mem_biUnion.mp hx
  have hne : siteCell L d K x ≠ u := by
    rw [show siteCell L d K x = v from (mem_filter.mp hcell).2]
    exact fun he => (mem_sdiff.mp hu).2 (he ▸ hv)
  have hdist := center_distance hd h.hK h.hN hne
  rw [ptDist_symm] at hdis
  unfold ptDist siteToPoint at hdis
  dsimp only at hdis
  omega

theorem disagreements (h : Regime L d K) {s : ℕ} (hs : s ≤ d)
    {S G : Labels} (hG : B.reaches G) (hsub : S ⊆ B.points)
    (hforward : ∀ x ∈ G, ∃ y ∈ S, ptDist y x ≤ s)
    (hback : ∀ y ∈ S, ∃ a ∈ B.allowed.image siteToPoint, ptDist a y ≤ d-s) :
    B.k ≤ 8*(badEdges (gridNNEdges B.activeCore) S).card := by
  have hd : 1 ≤ d := le_trans (by decide) h.hd
  have hw := (cell_width_bounds hd h.hK h.hN).1
  have hB : B.k ≤ 2*(B.occupied \ B.art).card := by
    have hsplit := card_sdiff_add_card_inter B.occupied B.art
    have hb : 2*(B.occupied ∩ B.art).card ≤ B.k := B.boundary
    unfold k at *
    omega
  refine crossing (B := B.occupied \ B.art) (W := B.cells \ B.occupied)
    hd hw (gridNNEdges_allSides B.activeCore) (fun _ hu => B.sub (mem_sdiff.mp hu).1)
    (fun _ hu => (mem_sdiff.mp hu).1) ?_ ?_ hB B.empty (B.k_le h)
  · intro u hu
    obtain ⟨x,hx,y,hy,hxy⟩ := hG u hu
    obtain ⟨z,hz,hzy⟩ := hforward y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp (hsub hz)
    refine ⟨siteToPoint w,B.occupied_witness h hu hx ?_,hz⟩
    rw [← ptDist_siteToPoint]
    have htri := ptDist_triangle (siteToPoint x) y (siteToPoint w)
    rw [ptDist_symm y (siteToPoint w)] at htri
    omega
  · intro u hu
    refine ⟨cellCenter L d K u,B.empty_witness h hu ?_⟩
    intro y hy
    obtain ⟨a,ha,hdist⟩ := hback y hy
    exact ⟨a,ha,by omega⟩

end Box

end
end Paper.ReviewSlide
