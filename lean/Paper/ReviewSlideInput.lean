import Paper.ReviewSlideActive
import Paper.ShellCutDensity

/-!
# The restricted coefficient bound for an arbitrary entangled density at the cut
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

open Paper.ShellCut
namespace Plan

variable {L d K r : ℕ} (P : Plan L d K r) (M : Finset (Site L))

theorem sign_abs (a : P.Pattern M) (x : P.Aux) : |P.sign M a x| = 1 := by
  unfold sign
  rw [abs_prod]
  exact prod_eq_one fun _ _ => by split_ifs <;> norm_num

variable (h : Nonempty P.Wire)

def restrictedCoeff (a : P.Pattern M) : Word P.Wire → ℝ :=
  evolve (fun j => {P.edge h j}) (selected P.relaxedSites P.marks (P.family M a)) P.activeList.length

def accepted (i : Fin r) :=
  permitted P.tag (fun j => {P.edge h j}) P.activeList.length P.marks i

def w := swapFlow P.relaxedSites (P.edge h) P.activeList.length

theorem survivor (a : P.Pattern M) (H : Finset P.Wire)
    (hH : H ∈ retainedLabels (P.restrictedCoeff M h a)) :
    sectionOf P.tag H ∈ goodChoices (P.accepted h) := by
  obtain ⟨q,hq,hs⟩ := (mem_retainedLabels _ _).mp hH
  have hi : ∀ j < P.activeList.length, ∀ e ∈ ({P.edge h j} : Matching P.Wire),
      P.tag e.1 = P.tag e.2 := by
    intro j hj e he
    rw [mem_singleton.mp he]
    exact P.inside h j hj
  apply Paper.CycleCircuit.Local.good_mem
  intro i
  refine permitted_of_hits P.tag _ _ hi P.marks P.marks_tag _ i ?_
  intro A hA
  rw [assemble_sections]
  exact hit_from_coeff (fun j => {P.edge h j}) (selected P.relaxedSites P.marks (P.family M a)) A
    (fun p hp => selected_hits _ _ _ p hp i A hA) _ q hq H
    (by rw [coeff_indicator,if_pos hs]; positivity)

def admissible :=
  univ.filter fun H : Finset P.Wire => sectionOf P.tag H ∈ goodChoices (P.accepted h)

theorem restricted_comparison (a : P.Pattern M) (q : Word P.Wire) :
    0 ≤ P.restrictedCoeff M h a q ∧
    P.restrictedCoeff M h a q ≤ ∑ H ∈ P.admissible h, P.w h H * swapCoeff H q ∧
    (∑ H ∈ P.admissible h, P.w h H * swapCoeff H q) ≤ ∑ H, P.w h H * swapCoeff H q := by
  have hn (H : Finset P.Wire) : 0 ≤ P.w h H * swapCoeff H q := by
    exact mul_nonneg (flow_nonneg _ _ _ H)
      (by rw [coeff_indicator]; split_ifs <;> positivity)
  refine ⟨(coefficient_bound _ _ _ (P.edge_proper h) P.marks (P.family M a) q).1,?_,
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun H _ _ => hn H)⟩
  refine (restricted_bound P.relaxedSites _ _ (P.edge_proper h)
    (fun p => (selected_bound P.relaxedSites P.marks (P.family M a) p).2) q).trans ?_
  exact sum_le_sum_of_subset_of_nonneg
    (fun H hH => mem_filter.mpr ⟨mem_univ _,P.survivor M h a H hH⟩) (fun H _ _ => hn H)

theorem retained_product (a : P.Pattern M) :
    (∑ H ∈ retainedLabels (P.restrictedCoeff M h a), P.w h H) ≤
      ∏ i, (P.box i).restricted (P.box i).support := by
  refine (retained_mass P.tag P.relaxedSites (P.edge h) _ (P.inside h)
    _ (P.accepted h) (P.survivor M h a)).trans ?_
  refine prod_le_prod (fun _ _ => sum_nonneg fun _ _ => local_nonneg _ _ _ _ _ _) ?_
  intro i _
  rw [← P.relaxed_eq i]
  exact local_mass (P.box i) P.tag P.point P.point_injective P.relaxedSites
    (P.edge h) P.activeList.length (P.inside h) P.marks i (P.tagged_image i)
    (P.ordered h i) (P.permitted_reach h i)

open scoped ComplexOrder
variable {ρ : Mat (Register P.Wire P.Aux)}

theorem mixed_pattern (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (a : P.Pattern M) :
    (∑ q, P.restrictedCoeff M h a q * (ρ * jointPauli q (P.sign M a)).trace.re ^ 2) ≤
      ∏ i, (P.box i).restricted (P.box i).support :=
  (density_restricted hρ ht (P.sign_abs M a) _ _ _ (P.edge_proper h)
    (fun p => (selected_bound P.relaxedSites P.marks (P.family M a) p).2)).trans
    (P.retained_product M h a)

theorem mixed_input (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (∑ a : P.Pattern M, ∑ q, P.restrictedCoeff M h a q *
      (ρ * jointPauli q (P.sign M a)).trace.re ^ 2) ≤
      ∏ i, ((2:ℝ)^(P.box i).J.card * (P.box i).restricted (P.box i).support) := by
  refine (sum_le_sum (s := univ) (fun a _ => P.mixed_pattern M h hρ ht a)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (P.pattern_bound M)
    (prod_nonneg fun i _ => (P.box i).nonnegative _)

end Plan

end
end Paper.ReviewSlide
