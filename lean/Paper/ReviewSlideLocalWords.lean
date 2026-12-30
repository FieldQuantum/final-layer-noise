import Paper.ReviewSlideWordParts

/-!
# Factorization of the occupied support test and the restricted Pauli flow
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


namespace Plan
open Words
variable {L d K r : ℕ}
variable (P : Plan L d K r) (M : Finset (Site L)) (a : P.Pattern M)

def validPart (i : Fin r) (S : Finset P.Wire) : Prop :=
  (∀ v ∈ S, v.val ∈ P.kept M) ∧
    ∀ u ∈ (P.box i).occupied, ∃ x ∈ P.combine M S a, siteCell L d K x.1 = u

theorem family_split (S : Finset P.Wire) :
    S ∈ P.family M a ↔ ∀ i, P.validPart M a i (sectionOf P.tag S i).val := by
  constructor
  · intro h i
    obtain ⟨hS,hkeep⟩ := mem_filter.mp h
    refine ⟨fun v hv => (mem_filter.mp (mem_powerset.mp hS (mem_filter.mp hv).1)).2,?_⟩
    intro u hu
    obtain ⟨x,hx,he⟩ := hkeep i u hu
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
    rcases (mem_filter.mp hx).2 with ⟨v,hv,hvx⟩|hw
    · have hv' : v.1 ∈ cellSites L d K u := by
        rw [hvx]
        exact mem_filter.mpr ⟨mem_univ _,he⟩
      have ht := (P.tag_eq v i).mpr ((P.box i).allowed_sub P.regime
        (mem_biUnion.mpr ⟨u,hu,hv'⟩))
      exact Or.inl ⟨v,mem_filter.mpr ⟨hv,ht⟩,hvx⟩
    exact Or.inr hw
  intro h
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(h (P.tag v)).1 v (mem_filter.mpr ⟨hv,rfl⟩)⟩
  intro i u hu
  obtain ⟨x,hx,he⟩ := (h i).2 u hu
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
  rcases (mem_filter.mp hx).2 with ⟨v,hv,hvx⟩|hw
  · exact Or.inl ⟨v,(mem_filter.mp hv).1,hvx⟩
  exact Or.inr hw

def partSeed (i : Fin r) (q : Part P.tag i) : ℝ :=
  if P.validPart M a i (wordSupport q.val) then relaxed P.relaxedSites q.val else 0

theorem selected_parts (p : Word P.Wire) :
    selected P.relaxedSites P.marks (P.family M a) p =
    ∏ i, P.partSeed M a i (splitWord P.tag p i) := by
  have hh : wordSupport p ∈ P.family M a ∧ hitsAll P.marks (wordSupport p) ↔
      ∀ i, P.validPart M a i (wordSupport (splitWord P.tag p i).val) := by
    simp_rw [Words.support]
    exact ⟨fun h => (P.family_split M a _).mp h.1, fun h =>
      let hs := (P.family_split M a _).mpr h
      ⟨hs,P.family_hits M a _ hs⟩⟩
  unfold selected partSeed
  rw [Fintype.prod_ite_zero]
  by_cases ht : ∀ i, P.validPart M a i (wordSupport (splitWord P.tag p i).val)
  · rw [if_pos (hh.mpr ht),if_pos ht]
    exact Words.allowed P.tag P.relaxedSites p
  rw [if_neg (mt hh.mp ht),if_neg ht]

variable (h : Nonempty P.Wire)

def partCoeff :=
  coeff P.tag (P.partSeed M a) (P.edge h) P.activeList.length

theorem split_restricted (q : Word P.Wire) :
    P.restrictedCoeff M h a q = ∏ i, P.partCoeff M a h i (splitWord P.tag q i) :=
  split_evolve P.tag _ _ (P.selected_parts M a) _ _ (P.inside h) q

theorem product_restricted (q : ∀ i, Part P.tag i) :
    P.restrictedCoeff M h a (joinWord P.tag q) = ∏ i, P.partCoeff M a h i (q i) := by
  rw [P.split_restricted M a h,split_join]

end Plan

end
end Paper.ReviewSlide
