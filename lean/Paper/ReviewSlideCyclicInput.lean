import Paper.ReviewSlideCyclicMoment
import Paper.ReviewSlidePaths

/-!
# Restricted input coefficients for an arbitrary joint density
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

open Paper.ShellCut
open scoped ComplexOrder

namespace Setup

variable (S : Setup σ L d K r) (M : Finset (Site L)) (h : Nonempty S.cut.Wire)

abbrev coeff (a : S.cut.Pattern M) := S.cut.inputCoeff M (S.plan.keep M) h a

def allowedPieces (i : Fin r) :=
  permitted S.tag (fun j => {S.cut.edge h j}) S.cut.activeList.length S.marks i

def weights := swapFlow S.cut.relaxedSites (S.cut.edge h) S.cut.activeList.length

theorem coeff_eq (a : S.cut.Pattern M) :
    S.coeff M h a = evolve (fun j => {S.cut.edge h j})
      (selected S.cut.relaxedSites S.marks (S.cut.family M (S.plan.keep M) a))
      S.cut.activeList.length := by
  rw [coeff,S.cut.inputCoeff_eq M (S.plan.keep M) h a r,funext (S.selected_eq M a)]

open Paper.ReviewSlide.Paths in
theorem restricted_paths (a : S.cut.Pattern M) (q : Word S.cut.Wire) :
    let E : ℕ → Matching S.cut.Wire := fun j => {S.cut.edge h j}
    let c := selected S.cut.relaxedSites S.marks (S.cut.family M (S.plan.keep M) a)
    let t := S.cut.activeList.length
    S.coeff M h a q = ∑ p : Route S.cut.Wire t, if valid E t p q then
      c (start t p q) * (1/15:ℝ)^Paths.count E t p else 0 := by
  rw [S.coeff_eq]
  exact path_sum _ _ _ _

theorem survivor (a : S.cut.Pattern M) (H : Finset S.cut.Wire)
    (hH : H ∈ retainedLabels (S.coeff M h a)) :
    sectionOf S.tag H ∈ goodChoices (S.allowedPieces h) := by
  rw [S.coeff_eq] at hH
  obtain ⟨q,hq,hs⟩ := (mem_retainedLabels _ _).mp hH
  have hi : ∀ j < S.cut.activeList.length, ∀ e ∈ ({S.cut.edge h j} : Matching S.cut.Wire),
      S.tag e.1 = S.tag e.2 := by
    intro j hj e he
    rw [mem_singleton.mp he]
    exact S.inside h j hj
  apply Paper.CycleCircuit.Local.good_mem
  intro i
  refine permitted_of_hits S.tag _ _ hi S.marks S.marks_tag _ i ?_
  intro A hA
  rw [assemble_sections]
  exact hit_from_coeff (fun j => {S.cut.edge h j})
    (selected S.cut.relaxedSites S.marks (S.cut.family M (S.plan.keep M) a)) A
    (fun p hp => selected_hits _ _ _ p hp i A hA) _ q hq H
    (by rw [coeff_indicator,if_pos hs]; positivity)

def admissible :=
  univ.filter fun H : Finset S.cut.Wire => sectionOf S.tag H ∈ goodChoices (S.allowedPieces h)

theorem restricted_comparison (a : S.cut.Pattern M) (q : Word S.cut.Wire) :
    0 ≤ S.coeff M h a q ∧
    S.coeff M h a q ≤ ∑ H ∈ S.admissible h, S.weights h H * swapCoeff H q ∧
    (∑ H ∈ S.admissible h, S.weights h H * swapCoeff H q) ≤
      ∑ H, S.weights h H * swapCoeff H q := by
  have hn (H : Finset S.cut.Wire) : 0 ≤ S.weights h H * swapCoeff H q := by
    exact mul_nonneg (flow_nonneg _ _ _ H)
      (by rw [coeff_indicator]; split_ifs <;> positivity)
  refine ⟨(S.cut.inputCoeff_bound M (S.plan.keep M) h a q).1,?_,
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun H _ _ => hn H)⟩
  have hc := restricted_bound S.cut.relaxedSites _ _ (S.cut.edge_proper h)
    (fun p => (selected_bound S.cut.relaxedSites S.marks
      (S.cut.family M (S.plan.keep M) a) p).2) q
  rw [← S.coeff_eq] at hc
  exact hc.trans (sum_le_sum_of_subset_of_nonneg
    (fun H hH => mem_filter.mpr ⟨mem_univ _,S.survivor M h a H hH⟩) (fun H _ _ => hn H))

theorem retained_product (a : S.cut.Pattern M) :
    (∑ H ∈ retainedLabels (S.coeff M h a), S.weights h H) ≤
      ∏ i, (S.plan.box i).scheduledRestricted σ ((S.plan.box i).scheduledSupport σ) := by
  refine (retained_mass S.tag S.cut.relaxedSites (S.cut.edge h) _ (S.inside h)
    _ (S.allowedPieces h) (S.survivor M h a)).trans ?_
  refine prod_le_prod (fun _ _ => sum_nonneg fun _ _ => local_nonneg _ _ _ _ _ _) ?_
  intro i _
  rw [← S.relaxed_eq i]
  exact local_mass (σ := σ) (S.plan.box i) S.tag S.cut.point S.cut.point_injective
    S.cut.relaxedSites (S.cut.edge h) S.cut.activeList.length (S.inside h)
    S.marks i (S.tagged_image i) (S.ordered h i) (S.permitted_reach h i)

variable {ρ : Mat (Register S.cut.Wire S.cut.Aux)}

theorem mixed_pattern (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (a : S.cut.Pattern M) :
    (∑ q, S.coeff M h a q * (ρ * jointPauli q (S.cut.sign M a)).trace.re ^ 2) ≤
      ∏ i, (S.plan.box i).scheduledRestricted σ ((S.plan.box i).scheduledSupport σ) :=
  (S.cut.mixed_input M (S.plan.keep M) h a hρ ht).trans (S.retained_product M h a)

theorem mixed_input (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (∑ a : S.cut.Pattern M, ∑ q, S.coeff M h a q *
      (ρ * jointPauli q (S.cut.sign M a)).trace.re ^ 2) ≤
      ∏ i, ((2:ℝ)^((S.plan.box i).scheduledJ σ).card *
        (S.plan.box i).scheduledRestricted σ ((S.plan.box i).scheduledSupport σ)) := by
  refine (sum_le_sum (s := univ) (fun a _ => S.mixed_pattern M h hρ ht a)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (S.pattern_count M)
    (prod_nonneg fun i _ => restricted_nonneg _ _ _)

end Setup

end
end Paper.ReviewSlideCyclic
