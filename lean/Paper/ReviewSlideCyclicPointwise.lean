import Paper.ReviewSlideCyclicAverage
import Paper.ReviewSlideCyclicRecord
import Paper.ReviewSlideCyclicLocal

/-!
# The projected estimate for each positive exterior record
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

open Paper.ReviewSlide.Cut (score weight)
open Projector (run branch before vector branch_moment Table)

namespace Setup
variable (S : Setup σ L d K r) (M : Finset (Site L))

def terminalMoment (φ : State (Site L)) :=
  ∑ T ∈ univ.filter (S.plan.keep M), ∫ G,
    ((innerState (run S.cut G φ) (applyZ (T.image Subtype.val) (run S.cut G φ))).re)^2
      ∂circuitHaar ↥S.cut.retained

/-- A normalized common state may be chosen separately for every
exterior record. The same product works for all such choices. -/
theorem terminal_moment (h : Nonempty S.cut.Wire) (φ : State (Site L))
    (hφ : normSqState φ = 1) :
    S.terminalMoment M φ ≤
      ∏ i, ((2:ℝ)^((S.plan.box i).scheduledJ σ).card *
        (S.plan.box i).scheduledRestricted σ ((S.plan.box i).scheduledSupport σ)) := by
  let μ : Measure Unit := Measure.dirac ()
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  let ψ : Unit → Config S.cut.Wire → S.cut.Aux → ℂ := fun _ x a => φ (S.cut.merge x a)
  have hn : ∀ ξ, ∑ x, ∑ a, ‖ψ ξ x a‖^2 = 1 := by
    intro ξ
    let eqv : (Config S.cut.Wire × S.cut.Aux) ≃ Config (Site L) := {
      toFun := fun p => S.cut.merge p.1 p.2
      invFun := fun x => (fun v => x v.1, fun w => x w.1)
      left_inv := fun ⟨a,b⟩ =>
        Prod.ext (funext fun v => by simp [Cut.merge,v.2]) (funext fun w => by simp [Cut.merge,w.2])
      right_inv := fun x => funext fun v => by
        by_cases hv : v ∈ S.cut.touched <;> simp [Cut.merge,hv]
    }
    rw [← Fintype.sum_prod_type']
    change ∑ p : Config S.cut.Wire × S.cut.Aux, ‖φ (eqv p)‖ ^ 2 = 1
    rw [Equiv.sum_comp eqv (fun x => ‖φ x‖ ^ 2)]
    exact hφ
  have he : S.terminalMoment M φ =
      ∑ a : S.cut.Pattern M, ∑ p : Word S.cut.Wire,
        selected S.cut.relaxedSites S.marks (S.cut.family M (S.plan.keep M) a) p *
          heisAvg μ ψ (S.cut.sign M a) S.cut.activeList 0 p := by
    have ht := ShellCut.layer_input_sum_eq S.cut.retained S.cut.touched
      (S.plan.kept M) S.cut.relaxedSites
      (fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hv).1⟩)
      S.cut.endpoints (S.plan.keep M) S.marks μ (fun _ => φ) (fun _ => measurable_const)
      S.cut.active_touch (S.family_hits M)
    refine Eq.trans ?_ ht
    refine sum_congr rfl fun T _ => ?_
    rw [integral_const]
    simp
    rfl
  rw [he]
  refine (sum_le_sum (s := univ) (fun a _ => S.uniform_pattern M h μ ψ hn
    (fun _ _ => measurable_const) a)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (S.pattern_count M)
    (prod_nonneg fun i _ => restricted_nonneg _ _ _)

variable (E : Finset (Site L)) (e : ↥E → Bool) (U : Table σ L d)

theorem conditional_moment (he : Disjoint E S.cut.region)
    (hp : 0 < weight E e (before S.cut E U)) :
    Slice.moment (circuitHaar (Index σ L d)) (univ.filter (S.plan.keep M))
      (branch S.cut E (S.plan.kept M) e U) ≤
      ∏ i, ((2:ℝ)^((S.plan.box i).scheduledJ σ).card *
        (S.plan.box i).scheduledRestricted σ ((S.plan.box i).scheduledSupport σ)) := by
  by_cases hr : r = 0
  · subst r
    have h₀ : ∀ T : Finset ↥(S.plan.kept M), T = ∅ := by
      intro T
      ext v
      have h : v.1 ∈ S.plan.allowed := (mem_inter.mp v.2).1
      obtain ⟨i,_,_⟩ := mem_biUnion.mp h
      exact Fin.elim0 i
    unfold Slice.moment
    rw [sum_eq_single_of_mem ∅ (mem_filter.mpr ⟨mem_univ _,by simp [Plan.keep]⟩)
      (fun T _ hn => (hn (h₀ T)).elim)]
    have hw (G) : walsh (branch S.cut E (S.plan.kept M) e U G) ∅ = 1 := by
      simpa [walsh,character] using Projector.branch_sum S.cut E (S.plan.kept M) he e U G hp
    simp [hw]
  rw [branch_moment S.cut E e U he hp]
  exact S.terminal_moment M (S.wire_nonempty ⟨0,Nat.pos_of_ne_zero hr⟩) _
    (Projector.vector_norm S.cut E e U hp)

theorem conditional_sqrt (he : Disjoint E S.cut.region)
    (hp : 0 < weight E e (before S.cut E U)) :
    Real.sqrt (Slice.moment (circuitHaar (Index σ L d)) (univ.filter (S.plan.keep M))
      (branch S.cut E (S.plan.kept M) e U)) ≤
      ∏ i, (S.plan.box i).scheduledAmplitude σ := by
  refine Real.sqrt_le_iff.mpr ⟨prod_nonneg (fun _ _ => amplitude_nonneg _ _),?_⟩
  rw [←prod_pow]
  simp only [amplitude_sq]
  exact S.conditional_moment M E e U he hp

theorem score_product (he : Disjoint E S.cut.region) :
    (∫ U, Paper.ReviewSlide.Cut.score E (S.plan.kept M) (univ.filter (S.plan.keep M))
      (state σ L d U) ∂circuitHaar (Index σ L d)) ≤
      ∏ i, (S.plan.box i).scheduledAmplitude σ :=
  Projector.uniform_bound S.cut E _ _ he inter_subset_left
    (fun U e hp => S.conditional_sqrt M E e U he hp)

end Setup

end
end Paper.ReviewSlideCyclic
