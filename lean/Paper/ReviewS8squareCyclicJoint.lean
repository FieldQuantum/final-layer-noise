import Paper.ReviewS8squareCyclicWords

/-!
# Reassembling local Pauli coefficients into a single signed joint swap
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


open scoped ComplexOrder Kronecker
variable {ρ : Mat (Register P.cut.Wire P.cut.Aux)}

/-- Group the Pauli words by box and then sum them under the joint trace.
The cut state is a single positive matrix on all wires and ancillary registers. -/
theorem joint_swap_expansion (hρ : ρ.PosSemidef) (H : ∀ i, Piece P.tag i) :
    (∑ q : ∀ i, Part P.tag i, (∏ i, swapCoeff (H i).val (q i).val) *
      (ρ * jointPauli (joinWord P.tag q) (P.cut.sign M a)).trace.re ^ 2) =
    ((ρ ⊗ₖ ρ) * jointSwap (assemble P.tag H) (P.cut.sign M a)).trace.re := by
  have he := swap_trace_expansion ρ (assemble P.tag H) (P.cut.sign M a)
  have hh : ((ρ ⊗ₖ ρ) * jointSwap (assemble P.tag H) (P.cut.sign M a)).trace =
      ((∑ q, swapCoeff (assemble P.tag H) q *
        (ρ * jointPauli q (P.cut.sign M a)).trace.re ^ 2 : ℝ) : ℂ) := by
    rw [he,Complex.ofReal_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_pow,←signed_trace_real hρ q (P.cut.sign M a)]
  rw [hh,Complex.ofReal_re]
  refine Fintype.sum_equiv (equivalence P.tag).symm _ _ fun q => ?_
  change _ = swapCoeff (assemble P.tag H) (joinWord P.tag q) *
    (ρ * jointPauli (joinWord P.tag q) (P.cut.sign M a)).trace.re ^ 2
  rw [Words.split_swap P.tag,section_assemble,split_join]

theorem joint_swap_le (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (H : ∀ i, Piece P.tag i) :
    ((ρ ⊗ₖ ρ) * jointSwap (assemble P.tag H) (P.cut.sign M a)).trace.re ≤ 1 := by
  have hh : ((ρ ⊗ₖ ρ) * jointSwap (assemble P.tag H) (P.cut.sign M a)).trace =
      ((∑ q, swapCoeff (assemble P.tag H) q *
        (ρ * jointPauli q (P.cut.sign M a)).trace.re ^ 2 : ℝ) : ℂ) := by
    rw [swap_trace_expansion,Complex.ofReal_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_pow,←signed_trace_real hρ q (P.cut.sign M a)]
  rw [hh,Complex.ofReal_re]
  exact density_swap hρ ht _ (P.cut.sign_abs M a)

variable (h : Nonempty P.cut.Wire)

def jointWeight (H : ∀ i, Piece P.tag i) :=
  ∏ i, localWeight P.tag P.cut.relaxedSites (P.cut.edge h) P.cut.activeList.length i (H i)

theorem jointWeight_nonneg (H : ∀ i, Piece P.tag i) : 0 ≤ P.jointWeight h H :=
  prod_nonneg fun _ _ => local_nonneg _ _ _ _ _ _

theorem joint_comparison (hρ : ρ.PosSemidef) :
    (∑ q : ∀ i, Part P.tag i, (∏ i, P.partCoeff M a h i (q i)) *
      (ρ * jointPauli (joinWord P.tag q) (P.cut.sign M a)).trace.re ^ 2) ≤
    ∑ H ∈ goodChoices (P.allowedPieces h), P.jointWeight h H *
      ((ρ ⊗ₖ ρ) * jointSwap (assemble P.tag H) (P.cut.sign M a)).trace.re := by
  refine (sum_le_sum (s := univ) fun q _ =>
    mul_le_mul_of_nonneg_right (P.separated_bound M a h q).2 (sq_nonneg _)).trans ?_
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun H _ => ?_)
  rw [← Finset.mul_sum,P.joint_swap_expansion M a hρ]
  rfl

theorem joint_sum (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (∑ H ∈ goodChoices (P.allowedPieces h), P.jointWeight h H *
      ((ρ ⊗ₖ ρ) * jointSwap (assemble P.tag H) (P.cut.sign M a)).trace.re) ≤
      ∏ i, (P.plan.box i).scheduledRestricted σ ((P.plan.box i).scheduledSupport σ) := by
  refine (sum_le_sum (s := goodChoices (P.allowedPieces h)) fun H _ =>
    mul_le_of_le_one_right (P.jointWeight_nonneg h H) (P.joint_swap_le M a hρ ht H)).trans ?_
  rw [show P.jointWeight h = (fun H => ∏ i,
    localWeight P.tag P.cut.relaxedSites (P.cut.edge h) P.cut.activeList.length i (H i)) from rfl,
    choices_product]
  refine prod_le_prod (fun _ _ => sum_nonneg fun _ _ => local_nonneg _ _ _ _ _ _) ?_
  intro i _
  rw [← P.relaxed_eq i]
  exact local_mass (σ := σ) (P.plan.box i) P.tag P.cut.point P.cut.point_injective
    P.cut.relaxedSites (P.cut.edge h) P.cut.activeList.length (P.inside h)
    P.marks i (P.tagged_image i) (P.ordered h i) (P.permitted_reach h i)

/-- The finite-family counterpart of summing over the idle patterns after the
joint trace estimate. The matrix may be entangled across all rectangles. -/
theorem separated_density (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (∑ a : P.cut.Pattern M, ∑ q : ∀ i, Part P.tag i, (∏ i, P.partCoeff M a h i (q i)) *
      (ρ * jointPauli (joinWord P.tag q) (P.cut.sign M a)).trace.re ^ 2) ≤
      ∏ i, ((2:ℝ)^((P.plan.box i).scheduledJ σ).card *
        (P.plan.box i).scheduledRestricted σ ((P.plan.box i).scheduledSupport σ)) := by
  refine (sum_le_sum (s := univ) fun a _ => (P.joint_comparison M a h hρ).trans
    (P.joint_sum M a h hρ ht)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (P.pattern_count M)
    (prod_nonneg fun _ _ => restricted_nonneg _ _ _)

end
end Paper.ReviewSlideCyclic.Setup
