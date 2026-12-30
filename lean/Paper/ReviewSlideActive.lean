import Paper.ReviewSlideDuality
import Paper.ReviewSlideLocal

/-!
# Dropping genuinely idle wires and identifying the one-rectangle output weights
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

theorem flow_supported (V : Labels) (es : List Edge) (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V)
    (a : Labels → ℝ) (ha : ∀ S, ¬ S ⊆ V → a S = 0) :
    ∀ T, ¬ T ⊆ V → flowList V es a T = 0 := by
  induction es generalizing a with
  | nil => exact ha
  | cons e es ih =>
    have h := he e List.mem_cons_self
    exact ih (fun e he' => he e (List.mem_cons_of_mem _ he')) _
      (stepFlow_subset_eq Subset.rfl h.1 h.2 ha).2

theorem drop_inactive {V W U : Labels} (hu : U ⊆ V) (hs : V ⊆ W) (es : List Edge)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V) :
    ∑ T ∈ W.powerset, flowList W es (seedPts W U) T =
      ∑ T ∈ V.powerset, flowList V es (seedPts V U) T := by
  rw [← flowList_subset_eq hu hs es he]
  symm
  refine sum_subset (powerset_mono.mpr hs) fun T _ hn => ?_
  refine flow_supported V es he _ ?_ T (fun h => hn (mem_powerset.mpr h))
  intro S hh
  exact if_neg (fun h => hh (h.trans hu))

variable {L d K r : ℕ}

namespace Box
variable (B : Box L d K)

/-- Exactly the untouched sites in the occupied cells. -/
def J := B.allowed ∩ B.idleSites

def support := (B.allowed \ B.idleSites).image siteToPoint

def region (s : ℕ) := (growRegion B.sites B.wall d s).image siteToPoint

def upper (s : ℕ) := forwardLayersPts B.sites B.wall d (d/2) (s-d/2)

theorem J_le (h : Regime L d K) : B.J.card ≤ idleBound B.b d :=
  (card_le_card inter_subset_right).trans (B.idle_le h)

theorem support_sub : B.support ⊆ B.allowed.image siteToPoint := image_subset_image sdiff_subset

theorem support_region (h : Regime L d K) : B.support ⊆ B.region d := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  refine mem_image_of_mem _ (mem_filter.mpr ⟨B.allowed_sub h ha,?_⟩)
  by_contra hf
  apply hn
  rw [idle_mem]
  refine ⟨B.allowed_sub h ha,fun t _ e _ he => ?_⟩
  constructor
  · intro heq
    subst x
    exact hf (farFrom_mono he.2.2.1 (by omega))
  · intro heq
    subst x
    exact hf (farFrom_mono he.2.2.2 (by omega))

theorem upper_inside (s : ℕ) :
    ∀ e ∈ B.upper s, e.1 ∈ B.region s ∧ e.2 ∈ B.region s ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨k,hk,he'⟩ := List.mem_flatMap.mp he
  have h := List.mem_range.mp hk
  exact layerEdgesPts_in_growRegion (by omega) he'

theorem dual_evaluation (h : Regime L d K) :
    B.midpoint B.support = ∑ S ∈ (B.region d).powerset,
      forwardCoeff (B.region d) (B.upper d) S * (1/2:ℝ)^(S \ B.support).card := by
  have hs : B.region d ⊆ B.points :=
    image_subset_image (filter_subset _ _)
  have he : ∀ e ∈ B.high, e.1 ∈ B.region d ∧ e.2 ∈ B.region d := by
    intro e he
    have he' := B.upper_inside d e (List.mem_reverse.mp he)
    exact ⟨he'.1,he'.2.1⟩
  rw [midpoint,drop_inactive (B.support_region h) hs B.high he]
  exact duality (B.support_region h) (B.upper d) (B.upper_inside d)

theorem slice_cap (s : ℕ) :
    ∀ S ∈ (B.region s).powerset,
      0 ≤ forwardCoeff (B.region s) (B.upper s) S ∧ forwardCoeff (B.region s) (B.upper s) S ≤ 1 :=
  forward_cap (B.upper s) (B.upper_inside s)

theorem nonnegative (U : Labels) : 0 ≤ B.restricted U :=
  sum_nonneg fun S hs => flowList_nonneg _ (fun _ _ => seedPts_nonneg _ _ _) S (mem_filter.mp hs).1

end Box

namespace Plan
open Paper.ShellCut (imagePart)

variable (P : Plan L d K r)

theorem idle_eq (i : Fin r) : P.idle i = (P.box i).idleSites := by
  refine Subset.antisymm (P.idle_sub i) ?_
  intro x hx
  obtain ⟨hx,h⟩ := ((P.box i).idle_mem).mp hx
  refine mem_sdiff.mpr ⟨hx,?_⟩
  intro ht
  obtain ⟨k,hk,hk'⟩ := (mem_filter.mp ht).2
  obtain ⟨j,hj⟩ := (mem_filter.mp hk).2
  have heq : i = j := P.unique hx (hk'.elim (fun h => h ▸ hj.1) (fun h => h ▸ hj.2.1))
  subst j
  have hs := gateLayer_spec L d k
  have hl := h _ hs.1 _ hs.2 hj
  exact hk'.elim (fun he => hl.1 he.symm) (fun he => hl.2 he.symm)

theorem relaxed_eq (i : Fin r) :
    imagePart P.tag P.point P.relaxedSites i = (P.box i).support := by
  ext p
  constructor
  · intro hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,ht⟩ := mem_filter.mp hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp hx).2
    have he := P.unique ((P.tag_eq v i).mp ht) ((P.box j).allowed_sub P.regime hj)
    subst j
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hj,by
      rw [← P.idle_eq]
      exact fun h => (mem_sdiff.mp h).2 v.2⟩)
  intro hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  have hs := (P.box i).allowed_sub P.regime ha
  have ht : x ∈ P.touched := by
    by_contra h
    exact hn (P.idle_eq i ▸ mem_sdiff.mpr ⟨hs,h⟩)
  let v : P.Wire := ⟨x,ht⟩
  exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr
    ⟨i,mem_univ _,ha⟩⟩,(P.tag_eq v i).mpr hs⟩,rfl⟩

theorem pattern_bound (M : Finset (Site L)) : (Fintype.card (P.Pattern M) : ℝ) ≤
    ∏ i, (2:ℝ) ^ (P.box i).J.card := by
  have hsub : univ.filter (fun x => x ∈ P.kept M ∧ x ∉ P.touched) ⊆
      univ.biUnion (fun i => (P.box i).J) := by
    intro x hx
    obtain ⟨hx,ht⟩ := (mem_filter.mp hx).2
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_inter.mp hx).1
    have hs := (P.box i).allowed_sub P.regime hi
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hi,P.idle_sub i
      (mem_sdiff.mpr ⟨hs,ht⟩)⟩⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  unfold Pattern
  rw [Fintype.card_finset, Fintype.card_subtype, prod_pow_eq_pow_sum]
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hle

end Plan

end
end Paper.ReviewSlide
