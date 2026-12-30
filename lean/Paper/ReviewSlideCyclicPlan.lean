import Paper.ReviewSlideCyclicCut
import Paper.ReviewSlideLocal
import Paper.ReviewS8squareCyclicDefs

/-!
# Wire assignment and idle sites for separated S3 rectangles
-/

set_option autoImplicit false

namespace Paper.ReviewSlide.Box
open Finset Paper.LocalGeometry Paper.Circuit
noncomputable section
variable {L d K : ℕ} (B : Box L d K) (σ : ℕ → Fin 4)

def scheduledJ := B.allowed ∩ B.scheduledIdle σ

def scheduledSupport := (B.allowed \ B.scheduledIdle σ).image siteToPoint

def scheduledAmplitude :=
  Real.sqrt ((2:ℝ)^(B.scheduledJ σ).card) *
    Real.sqrt (B.scheduledRestricted σ (B.scheduledSupport σ))

end
end Paper.ReviewSlide.Box

namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LocalGeometry Paper.CycleCircuit Paper.SwapScheduleConcrete
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.ShellCut (Cut incident imagePart)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

/-- Only the physical order varies. Retain the original balanced cells,
allowed supports, box hypotheses and separation. -/
structure Setup (σ : ℕ → Fin 4) (L d K r : ℕ) where
  plan : Plan L d K r
  cyclic : DepthGeometry.Cyclic σ

namespace Setup

variable (S : Setup σ L d K r)

def cut := staticCut σ (fun i => (S.plan.box i).sites) (fun i => (S.plan.box i).allowed)
  (fun i => (S.plan.box i).allowed_sub S.plan.regime) S.plan.sep

def tag (x : S.cut.Wire) : Fin r :=
  (mem_biUnion.mp (show x.1 ∈ S.plan.region from (mem_filter.mp x.2).1)).choose

theorem tagged (x : S.cut.Wire) : x.1 ∈ (S.plan.box (S.tag x)).sites :=
  (mem_biUnion.mp (show x.1 ∈ S.plan.region from (mem_filter.mp x.2).1)).choose_spec.2

theorem tag_eq (x : S.cut.Wire) (i : Fin r) : S.tag x = i ↔ x.1 ∈ (S.plan.box i).sites :=
  ⟨fun hi => hi ▸ S.tagged x, fun hi => S.plan.unique (S.tagged x) hi⟩

theorem inside (h : Nonempty S.cut.Wire) (j : ℕ) (hj : j < S.cut.activeList.length) :
    S.tag (S.cut.edge h j).1 = S.tag (S.cut.edge h j).2 := by
  rw [S.cut.active_length] at hj
  obtain ⟨h₁,h₂⟩ := S.cut.edge_val h j hj
  obtain ⟨i,hi⟩ := (mem_filter.mp (S.cut.rev_retained j hj)).2
  refine ((S.tag_eq _ i).mpr ?_).trans ((S.tag_eq _ i).mpr ?_).symm
  · rw [h₁]; exact hi.1
  · rw [h₂]; exact hi.2.1

theorem idle_iff {i : Fin r} {x : Site L} (hx : x ∈ (S.plan.box i).sites) :
    x ∉ S.cut.touched ↔ x ∈ (S.plan.box i).scheduledIdle σ := by
  rw [Box.scheduledIdle_mem]
  constructor
  · intro hn
    refine ⟨hx, fun t ht e he hg => ?_⟩
    obtain ⟨k,hkt,hke⟩ := ShellCut.index_exists ht he
    have hret : k ∈ S.cut.retained :=
      mem_filter.mpr ⟨mem_univ _,i,by rw [hkt,hke]; exact hg⟩
    have hends := S.cut.endpoints k hret
    rw [hke] at hends
    exact ⟨fun h => hn (h.symm ▸ hends.1),fun h => hn (h.symm ▸ hends.2)⟩
  · rintro ⟨_,hn⟩ ht
    obtain ⟨_,k,hk,hxk⟩ := mem_filter.mp ht
    obtain ⟨j,hj⟩ := (mem_filter.mp hk).2
    have hij : i = j := S.plan.unique hx (incident_mem hj hxk).1
    subst j
    have hm := ShellCut.layerOf_spec σ L d k
    exact hxk.elim (hn _ hm.1 _ hm.2 hj).1 (hn _ hm.1 _ hm.2 hj).2

theorem active_cell {i : Fin r} {u : Point}
    (hu : u ∈ (S.plan.box i).occupied \ (S.plan.box i).art) {x : Site L}
    (hx : x ∈ cellSites L d K u) : x ∈ S.cut.touched := by
  obtain ⟨ho,ha⟩ := mem_sdiff.mp hu
  let B := S.plan.box i
  have hd := S.plan.regime.hd
  obtain ⟨k,hg,he⟩ := ReviewS8squareCyclic.non_artificial_cell_touched S.cyclic
    (by omega) S.plan.regime.hK S.plan.regime.hN B.hr B.hc B.hrM B.hcM B.allowed (B.sub ho) ha hx
  have hr : k ∈ S.cut.retained := mem_filter.mpr ⟨mem_univ _,i,hg⟩
  have hm := S.cut.endpoints k hr
  exact he.elim (fun h => h ▸ hm.1) (fun h => h ▸ hm.2)

theorem wire_nonempty (i : Fin r) : Nonempty S.cut.Wire := by
  let B := S.plan.box i
  have hk := B.positive
  have hb : 2 * (B.occupied ∩ B.art).card ≤ B.occupied.card := B.boundary
  have h : (B.occupied \ B.art).Nonempty := by
    have hf := card_inter_add_card_sdiff B.occupied B.art
    exact card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := h
  have hu' := mem_product.mp (B.sub (mem_sdiff.mp hu).1)
  have hg := grid_mem.mpr ⟨(mem_Icc.mp hu'.1).2.trans_lt B.hrM,
    (mem_Icc.mp hu'.2).2.trans_lt B.hcM⟩
  have hd := S.plan.regime.hd
  have hc : 0 < (cellSites L d K u).card := lt_of_lt_of_le (by positivity)
    (cellSites_card_bounds (by omega) S.plan.regime.hK S.plan.regime.hN hg).1
  obtain ⟨x,hx⟩ := card_pos.mp hc
  exact ⟨⟨x,S.active_cell hu hx⟩⟩

end Setup

end
end Paper.ReviewSlideCyclic
