import Paper.ArxivBox
import Paper.ArxivPatternRemainder
import Paper.ArxivPartition
import Paper.RouteRectanglesChoices

/-!
# SM S3, separated rectangles and the assignment to the two copies

Two distinct centers of a common residue class are at least five blocks
apart in one coordinate. This gives the required strict physical separation
even for rectangles reaching the corners of their neighborhoods. Assign a
center to the first copy whenever that copy admits a suitable box. Every
other selected center admits a box in the second copy.
-/

set_option autoImplicit false
namespace Paper.ArxivJoint
open Finset Real FinalLayer Paper.Circuit Paper.CoarseGrid Paper.LightCone
open Paper.ReviewSlide (Box boxCost block siteCell)
open Paper.CycleCircuit.Local (threshold depth_large)
open Paper.RouteRectangles (L1)
open scoped Classical
noncomputable section

variable {L d K : ℕ} {σ : ℕ → Fin 4} {T W U A B : Labels} {v w : Point}

theorem block_touch (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    {b : Box L d K} (hb : b.cells ⊆ nhbdCells (ReviewSlide.count L d K) K v)
    {x : Site L} (hx : x ∈ b.sites) : touch v (block L d K x) := by
  unfold Box.sites at hx
  rw [ReviewSlide.physRect_eq_biUnion_cells hd hk hn] at hx
  obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
  have he : siteCell L d K x = c := (mem_filter.mp hx).2
  obtain ⟨u,hu,hcell⟩ := mem_biUnion.mp (hb hc)
  have hu' : block L d K x = u :=
    (LocalEstimateConcrete.cellBlock_eq_iff_mem_blockCells hk
      (ReviewSlide.siteCell_in_grid hd hk hn x)).mpr (he.symm ▸ hcell)
  exact hu'.symm ▸ (mem_filter.mp hu).2

theorem physical_separation (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hs : separated 5 T) (hv : v ∈ T) (hw : w ∈ T) (hne : v ≠ w)
    {a b : Box L d K} (ha : a.cells ⊆ nhbdCells (ReviewSlide.count L d K) K v)
    (hb : b.cells ⊆ nhbdCells (ReviewSlide.count L d K) K w)
    {x y : Site L} (hx : x ∈ a.sites) (hy : y ∈ b.sites) :
    2*d < gridDist x y := by
  apply ReviewSlide.non_touch_blocks_dist_gt_2d hd hk hn
  have h := hs v hv w hw hne
  have h₁ := block_touch hd hk hn ha hx
  have h₂ := block_touch hd hk hn hb hy
  unfold touch at *
  omega

def Admits (L d K : ℕ) (A : Labels) (v : Point) : Prop :=
  ∃ b : Box L d K, b.cells ⊆ nhbdCells (ReviewSlide.count L d K) K v ∧
    b.occupied = A ∩ b.cells ∧ boxCost b ≤ exp (-(1/46080:ℝ)*d)

theorem admits_either (hd : threshold ≤ d) (hm : d ≤ K^4)
    (hv : v ∈ ArxivBoundaryMark.defects (ReviewSlide.count L d K) K A B) :
    Admits L d K A v ∨ Admits L d K B v := by
  obtain ⟨copy,b,hb,ho,hc⟩ := ArxivBox.select hd hm hv
  cases copy
  · exact Or.inl ⟨b,hb,ho,hc⟩
  · exact Or.inr ⟨b,hb,ho,hc⟩

/-- The bound holds also for an empty assignment. No extension of a box
family beyond its assigned centers is needed. -/
theorem assigned (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (hk : 1 ≤ K) (hs : 9*K^2 ≤ d) (hn : 1 ≤ ReviewSlide.count L d K)
    (M : Finset (Site L)) (R : Site L → Gate Qubit)
    (hsep : separated 5 T)
    (hU : ∀ v ∈ T, nhbdCells (ReviewSlide.count L d K) K v ⊆ U)
    (hA : ∀ v ∈ T, Admits L d K A v) :
    L1 σ d R M (ArxivPattern.indicator d K U A) ≤
      2^U.card * exp (-(1/46080:ℝ)*d*T.card) := by
  let e : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  have hex (i : Fin T.card) := hA (e i).val (e i).property
  unfold Admits at hex
  choose b hb ho hc using hex
  have hdist : ∀ i j, i ≠ j → ∀ x ∈ (b i).sites, ∀ y ∈ (b j).sites,
      2*d < gridDist x y := by
    intro i j hij x hx y hy
    have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    exact physical_separation (le_trans (by decide) (depth_large hd)) hk hn hsep
      (e i).property (e j).property hne (hb i) (hb j) hx hy
  refine (ArxivPattern.one_copy hσ hd hk hs hn M R U A b hdist
    (fun i => (hb i).trans (hU _ (e i).property)) ho).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ _i : Fin T.card, exp (-(1/46080:ℝ)*d) :=
      prod_le_prod (fun i _ => (exp_pos _).le) fun i _ => hc i
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,mul_comm _ (T.card:ℝ),exp_nat_mul]

end
end Paper.ArxivJoint
