import Paper.ReviewSlideCyclicPattern
import Paper.ReviewSlideWordParts

/-!
# The joint square, its product coefficients and the separated swap bound
-/

set_option autoImplicit false
namespace Paper.ReviewSlideCyclic.Setup
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites
open Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section


open Paper.ReviewSlide.Words Paper.ShellCut
variable {σ : ℕ → Fin 4} {L d K r : ℕ}
variable (P : Setup σ L d K r) (M : Finset (Site L)) (a : P.cut.Pattern M)

def validPart (i : Fin r) (S : Finset P.cut.Wire) : Prop :=
  (∀ v ∈ S, v.val ∈ (P.cut.allowed ∩ M)) ∧
    ∀ u ∈ (P.plan.box i).occupied, ∃ x ∈ P.cut.combine M S a, siteCell L d K x.1 = u

theorem family_split (S : Finset P.cut.Wire) :
    S ∈ P.cut.family M (P.plan.keep M) a ↔ ∀ i, P.validPart M a i (sectionOf P.tag S i).val := by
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
      have ht := (P.tag_eq v i).mpr ((P.plan.box i).allowed_sub P.plan.regime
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
  if P.validPart M a i (wordSupport q.val) then relaxed P.cut.relaxedSites q.val else 0

theorem selected_parts (p : Word P.cut.Wire) :
    selected P.cut.relaxedSites P.marks (P.cut.family M (P.plan.keep M) a) p =
    ∏ i, P.partSeed M a i (splitWord P.tag p i) := by
  have hh : wordSupport p ∈ P.cut.family M (P.plan.keep M) a ∧ hitsAll P.marks (wordSupport p) ↔
      ∀ i, P.validPart M a i (wordSupport (splitWord P.tag p i).val) := by
    simp_rw [Words.support]
    exact ⟨fun h => (P.family_split M a _).mp h.1, fun h =>
      let hs := (P.family_split M a _).mpr h
      ⟨hs,P.family_hits M a _ hs⟩⟩
  unfold selected partSeed
  rw [Fintype.prod_ite_zero]
  by_cases ht : ∀ i, P.validPart M a i (wordSupport (splitWord P.tag p i).val)
  · rw [if_pos (hh.mpr ht),if_pos ht]
    exact Words.allowed P.tag P.cut.relaxedSites p
  rw [if_neg (mt hh.mp ht),if_neg ht]

variable (h : Nonempty P.cut.Wire)

def partCoeff :=
  Words.coeff P.tag (P.partSeed M a) (P.cut.edge h) P.cut.activeList.length

theorem split_restricted (q : Word P.cut.Wire) :
    P.coeff M h a q = ∏ i, P.partCoeff M a h i (splitWord P.tag q i) :=
  by rw [P.coeff_eq]; exact split_evolve P.tag _ _ (P.selected_parts M a) _ _ (P.inside h) q

theorem product_restricted (q : ∀ i, Part P.tag i) :
    P.coeff M h a (joinWord P.tag q) = ∏ i, P.partCoeff M a h i (q i) := by
  rw [P.split_restricted M a h,split_join]

theorem product_pattern {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (ψ : Ξ → Config P.cut.Wire → P.cut.Aux → ℂ)
    (hn : ∀ u, ∑ x, ∑ b, ‖ψ u x b‖ ^ 2 = 1)
    (hm : ∀ x b, Measurable (fun u => ψ u x b)) :
    ∑ p, selected P.cut.relaxedSites P.marks (P.cut.family M (P.plan.keep M) a) p *
      heisAvg μ ψ (P.cut.sign M a) P.cut.activeList 0 p =
    ∫ ξ, ∑ q : ∀ i, Part P.tag i, (∏ i, P.partCoeff M a h i (q i)) *
      (jointDensity (ψ ξ) * jointPauli (joinWord P.tag q) (P.cut.sign M a)).trace.re ^ 2 ∂μ := by
  rw [P.fixed_pattern M h μ ψ hn hm a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  symm
  refine Fintype.sum_equiv (equivalence P.tag).symm _ _ fun q => ?_
  rw [←P.product_restricted M a h q]
  rfl

theorem separated_bound (q : ∀ i, Part P.tag i) :
    0 ≤ (∏ i, P.partCoeff M a h i (q i)) ∧
    (∏ i, P.partCoeff M a h i (q i)) ≤
      ∑ H ∈ goodChoices (P.allowedPieces h),
        (∏ i, localWeight P.tag P.cut.relaxedSites (P.cut.edge h) P.cut.activeList.length i (H i)) *
        ∏ i, swapCoeff (H i).val (q i).val := by
  rw [←P.product_restricted M a h q]
  have hh := P.restricted_comparison M h a (joinWord P.tag q)
  refine ⟨hh.1,hh.2.1.trans_eq ?_⟩
  rw [admissible,sum_filter]
  have ha : goodChoices (P.allowedPieces h) =
      univ.filter (fun H => H ∈ goodChoices (P.allowedPieces h)) := by ext; simp
  conv_rhs => rw [ha,sum_filter]
  refine Fintype.sum_equiv (splitEquiv P.tag) _ _ ?_
  intro H
  rw [weights,interleaved P.tag _ _ _ (P.inside h),Words.split_swap P.tag H (joinWord P.tag q),split_join]
  rfl



end
end Paper.ReviewSlideCyclic.Setup
