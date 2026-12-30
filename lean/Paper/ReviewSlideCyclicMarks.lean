import Paper.ReviewSlideCyclicPlan
import Paper.ReviewS8squareCyclicOrder

/-!
# Identification of marked wires with the scheduled physical boxes
-/

set_option autoImplicit false
namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.CircuitDisintegration
open Paper.LocalEstimateConcrete Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ShellCut (Cut incident imagePart localList localList_inside)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

namespace Setup
variable (S : Setup σ L d K r)

theorem relaxed_eq (i : Fin r) :
    imagePart S.tag S.cut.point S.cut.relaxedSites i = (S.plan.box i).scheduledSupport σ := by
  ext p
  constructor
  · intro hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,ht⟩ := mem_filter.mp hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp hx).2
    have hs := (S.tag_eq v i).mp ht
    have he := S.plan.unique hs ((S.plan.box j).allowed_sub S.plan.regime hj)
    subst j
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hj,fun h => (S.idle_iff hs).mpr h v.2⟩)
  intro hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  have hs := (S.plan.box i).allowed_sub S.plan.regime ha
  have ht : x ∈ S.cut.touched := Classical.byContradiction fun h => hn ((S.idle_iff hs).mp h)
  let v : S.cut.Wire := ⟨x,ht⟩
  exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr
    ⟨i,mem_univ _,ha⟩⟩,(S.tag_eq v i).mpr hs⟩,rfl⟩

theorem pattern_count (M : Finset (Site L)) :
    (Fintype.card (S.cut.Pattern M) : ℝ) ≤
      ∏ i, (2:ℝ) ^ ((S.plan.box i).scheduledJ σ).card := by
  have hsub : univ.filter (fun x => x ∈ S.cut.allowed ∩ M ∧ x ∉ S.cut.touched) ⊆
      univ.biUnion (fun i => (S.plan.box i).scheduledJ σ) := by
    intro x hx
    obtain ⟨hx,ht⟩ := (mem_filter.mp hx).2
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_inter.mp hx).1
    have hs := (S.plan.box i).allowed_sub S.plan.regime hi
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hi,(S.idle_iff hs).mp ht⟩⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  unfold Cut.Pattern
  rw [Fintype.card_finset, Fintype.card_subtype, prod_pow_eq_pow_sum]
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hle

def marks (i : Fin r) : Set (Set S.cut.Wire) :=
  {A | ∃ u ∈ (S.plan.box i).occupied \ (S.plan.box i).art,
    A = {v | v.1 ∈ cellSites L d K u}}

theorem marks_tag : ∀ i, ∀ A ∈ S.marks i, ∀ x ∈ A, S.tag x = i := by
  rintro i A ⟨u,hu,rfl⟩ x hx
  exact (S.tag_eq x i).mpr ((S.plan.box i).allowed_sub S.plan.regime
    (mem_biUnion.mpr ⟨u,(mem_sdiff.mp hu).1,hx⟩))

theorem tagged_image (i : Fin r) :
    imagePart S.tag S.cut.point univ i ⊆ (S.plan.box i).points := by
  intro p hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  exact mem_image_of_mem _ ((S.tag_eq v i).mp (mem_filter.mp hv).2)

theorem family_hits (M : Finset (Site L)) (a : S.cut.Pattern M) (T : Finset S.cut.Wire)
    (hs : T ∈ S.cut.family M (S.plan.keep M) a) : hitsAll S.marks T := by
  rintro i A ⟨u,hu,rfl⟩
  have hk : S.plan.keep M (S.cut.combine M T a) := (mem_filter.mp hs).2
  obtain ⟨x,hx,he⟩ := hk i u (mem_sdiff.mp hu).1
  have hx' : x.1 ∈ cellSites L d K u := mem_filter.mpr ⟨mem_univ _,he⟩
  rcases (mem_filter.mp hx).2 with ⟨v,hv,hvx⟩ | ⟨w,_,hwx⟩
  · exact ⟨v,show v.1 ∈ cellSites L d K u by rw [hvx]; exact hx',hv⟩
  · exact (w.2.2 (hwx.symm ▸ S.active_cell hu hx')).elim

theorem selected_eq (M : Finset (Site L)) (a : S.cut.Pattern M) (p : Word S.cut.Wire) :
    selected S.cut.relaxedSites (fun _ : Fin r => ∅) (S.cut.family M (S.plan.keep M) a) p =
    selected S.cut.relaxedSites S.marks (S.cut.family M (S.plan.keep M) a) p := by
  unfold selected
  apply if_congr _ rfl rfl
  exact ⟨fun h => ⟨h.1,S.family_hits M a _ h.1⟩,fun h => ⟨h.1,fun _ _ ha => False.elim ha⟩⟩

variable (h : Nonempty S.cut.Wire)

theorem ordered (i : Fin r) :
    localList S.tag S.cut.point (S.cut.edge h) S.cut.activeList.length i = (S.plan.box i).scheduledSequence σ := by
  have he := ReviewS8squareCyclic.heisEdgeList_filter_eq σ (d := d) (fun j => (S.plan.box j).sites)
    (fun j => (S.plan.box j).allowed) S.plan.disj i
  unfold localList
  rw [S.cut.active_length]
  refine Eq.trans ?_ he
  apply List.filterMap_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  obtain ⟨h₁,h₂⟩ := S.cut.edge_val h j hj'
  change _ = if hj : j < S.cut.indices.length then
    let e := (edges σ L d).get (S.cut.indices.get ⟨S.cut.indices.length - 1 - j, by omega⟩)
    if e.1 ∈ (S.plan.box i).sites then some (siteToPoint e.1, siteToPoint e.2) else none
    else none
  rw [dif_pos hj']
  unfold Cut.point
  simp only [S.tag_eq, h₁, h₂]

theorem cone_reach (A : Set S.cut.Wire) (y : S.cut.Wire)
    (hy : y ∈ cone (fun j => {S.cut.edge h j}) A S.cut.activeList.length) :
    ∃ x ∈ A, ptDist (S.cut.point x) (S.cut.point y) ≤ d := by
  rw [S.cut.active_length] at hy
  refine ReviewS8squareCyclic.heisCone_dist_le_d σ S.cut.retained S.cut.point (S.cut.edge h) S.cut.indices rfl ?_ ?_ A y hy
  · intro j hj
    obtain ⟨h₁,h₂⟩ := S.cut.edge_val h j hj
    exact ⟨congrArg siteToPoint h₁,congrArg siteToPoint h₂⟩
  · intro j₁ j₂ hj₁ hj₂ hne hlay
    obtain ⟨ha₁,ha₂⟩ := S.cut.edge_val h j₁ hj₁
    obtain ⟨hb₁,hb₂⟩ := S.cut.edge_val h j₂ hj₂
    have hnd : S.cut.indices.Nodup := List.Nodup.filter _ (List.nodup_finRange _)
    have hne' : S.cut.indices.get ⟨S.cut.indices.length - 1 - j₁, by omega⟩ ≠
        S.cut.indices.get ⟨S.cut.indices.length - 1 - j₂, by omega⟩ := by
      intro he
      have he' := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd he)
      dsimp only at he'
      omega
    obtain ⟨p,q,s,t⟩ := ShellCut.layer_disjoint hne' hlay
    exact ⟨fun hz => p (ha₁.symm.trans ((congrArg Subtype.val hz).trans hb₁)),
      fun hz => q (ha₁.symm.trans ((congrArg Subtype.val hz).trans hb₂)),
      fun hz => s (ha₂.symm.trans ((congrArg Subtype.val hz).trans hb₁)),
      fun hz => t (ha₂.symm.trans ((congrArg Subtype.val hz).trans hb₂))⟩

theorem permitted_reach (h : Nonempty S.cut.Wire) (i : Fin r) :
    ∀ H ∈ permitted S.tag (fun j => {S.cut.edge h j}) S.cut.activeList.length S.marks i,
      (S.plan.box i).reaches (H.val.image S.cut.point) := by
  intro H hH u hu
  let A : Set S.cut.Wire := {x | x.1 ∈ cellSites L d K u}
  have hA : A ∈ S.marks i := ⟨u,hu,rfl⟩
  obtain ⟨y,hy,hyH⟩ := (mem_filter.mp hH).2 A hA
  obtain ⟨x,hx,hxy⟩ := S.cone_reach h A y hy
  exact ⟨x.1,hx,S.cut.point y,mem_image_of_mem _ hyH,hxy⟩

end Setup

end
end Paper.ReviewSlideCyclic
