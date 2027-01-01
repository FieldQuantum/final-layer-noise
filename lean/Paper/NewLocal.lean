import Paper.ArxivLocalInterface
import Paper.ReviewS8squareCyclicRegister

/-!
# Uniform constants and register sizes in SM S3

The midpoint lemma uses the same constant on both positive terms.
The constrained sum runs on the register with the untouched occupied
sites removed. The cut state need not factor over the rectangles.
-/
set_option autoImplicit false
namespace Paper.NewLocal
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.CycleCircuit Paper.SpecialUnitary
open Paper.SwapScheduleConcrete Paper.CoarseGrid Paper.ReviewSlide
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical ComplexOrder
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

/-- A single box already certifies a nonempty tiling. -/
theorem regime_of_box (hd : threshold ≤ d) (B : Box L d (K_of_d d)) :
    Regime L d (K_of_d d) := by
  refine ReviewSlide.regime hd (K_of_d_pos (le_trans (by decide) (depth_large hd)))
    (ReviewS8squareCyclic.quarter_sized hd) ?_
  by_contra hn
  have hr := B.hrM
  rw [show ReviewSlide.count L d (K_of_d d) = 0 by omega, zero_mul] at hr
  omega

/-- The area contribution alone is at most 28800/d for all admissible
widths, including the original fourth-root width. -/
theorem area_term (hd : threshold ≤ d) (B : Box L d K) (h : Regime L d K) :
    B.sites.card * exp (-(areaExponent d)) ≤ 28800 / (d:ℝ) := by
  have := depth_large hd
  have hp : 0 < (d:ℝ) := by positivity
  have hv : (B.sites.card:ℝ) ≤ (120*d*K:ℝ)^2 := by exact_mod_cast B.sites_size h
  have he : exp (-(areaExponent d)) ≤ ((d:ℝ)^4)⁻¹ := by
    have he' := exp_le_exp.mpr (neg_le_neg (exponent_decay hd))
    rw [exp_neg (4 * _), show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log hp] at he'
    exact he'
  have hv' := hv.trans (geometry_scale hd h.small)
  refine (mul_le_mul hv' he (exp_pos _).le (by positivity)).trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hp]
  exact le_of_eq (by ring)

/-- SM 800–806, with C = 250000 in both places, C' = 280000 and
c = 1/3840. The constants do not depend on the box or the order. -/
theorem midpoint (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (B : Box L d (K_of_d d)) :
    let Z := B.scheduledMidpoint σ (B.scheduledSupport σ)
    let bound := 250000 * B.sites.card * exp (-(d:ℝ) / (3840 * log (d:ℝ))) +
      250000 * (1 + B.b*d*log (d:ℝ))
    0 < Z ∧ log Z ≤ bound ∧ bound ≤ 280000 * (1 + B.b*d*log (d:ℝ)) := by
  intro Z bound
  have h := regime_of_box hd B
  obtain ⟨hz,_⟩ := B.scheduledMidpoint_estimate hσ h hd _ (B.scheduledSupport_region σ h)
  have hp : 0 < (d:ℝ) := by have := depth_large hd; positivity
  have hl : 0 < log (d:ℝ) := by linarith only [log_large hd]
  have hd' : 1000000 ≤ (d:ℝ) := by
    linarith only [log_large hd, log_le_sub_one_of_pos hp]
  have ha := (area_term hd B h).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd')
  refine ⟨B.scheduledMidpoint_pos _ _, ?_, ?_⟩
  · unfold bound
    rw [neg_div, ← areaExponent, mul_assoc]
    have hx : 0 ≤ (B.sites.card:ℝ) * exp (-(areaExponent d)) := by positivity
    change log (B.scheduledMidpoint σ (B.scheduledSupport σ)) ≤ _
    linarith only [hz, hx]
  · unfold bound
    rw [neg_div, ← areaExponent, mul_assoc]
    linarith only [ha, show 0 ≤ (B.b:ℝ)*d*log (d:ℝ) by positivity]

/-- SM 717–726. The sum over the specified register excludes exactly
the idle occupied sites. Idle sites in empty cells can remain in V. -/
def weight (σ : ℕ → Fin 4) (B : Box L d K) : ℝ :=
  ∑ H ∈ (B.scheduledRegister σ).powerset.filter B.reaches,
    flowList (B.scheduledRegister σ) (B.scheduledSequence σ)
      (seedPts (B.scheduledRegister σ) (B.scheduledSupport σ)) H

/-- SM 529–536, 726 and 949–954. Keep the same restricted weights for
each factor of the joint, possibly entangled input. -/
theorem mixed_chain (S : ReviewSlideCyclic.Setup σ L d K r) (M : Finset (Site L))
    (i : Fin r) {ρ : Mat (ShellCut.Register S.cut.Wire S.cut.Aux)}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let W := ∏ j, (2:ℝ)^((S.plan.box j).scheduledJ σ).card * weight σ (S.plan.box j)
    (∑ a : S.cut.Pattern M, ∑ q, S.coeff M (S.wire_nonempty i) a q *
      (ρ * ShellCut.jointPauli q (S.cut.sign M a)).trace.re ^ 2) ≤ W ∧
    W ≤ ∏ j, (2:ℝ)^((S.plan.box j).scheduledJ σ).card *
      ((S.plan.box j).scheduledMidpoint σ ((S.plan.box j).scheduledSupport σ) *
        (4/5:ℝ)^((1/2304:ℝ)*d*(S.plan.box j).k)) := by
  dsimp only
  have hw (j : Fin r) : weight σ (S.plan.box j) =
      (S.plan.box j).scheduledRestricted σ ((S.plan.box j).scheduledSupport σ) :=
    ((S.plan.box j).restricted_without_idle σ S.plan.regime).symm
  simp_rw [hw]
  refine ⟨S.mixed_input M (S.wire_nonempty i) hρ ht,
    prod_le_prod (fun _ _ => mul_nonneg (by positivity)
      (ReviewSlideCyclic.restricted_nonneg _ _ _)) ?_⟩
  intro j _
  exact mul_le_mul_of_nonneg_left (ArxivLocalInterface.constrained_mass (S.plan.box j)
    S.cyclic S.plan.regime _ ((S.plan.box j).scheduledSupport_sub σ) (Or.inl rfl)) (by positivity)

end
end Paper.NewLocal
