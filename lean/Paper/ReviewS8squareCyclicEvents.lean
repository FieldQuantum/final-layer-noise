import Paper.ReviewS8squareCyclicGeometry
import Paper.ReviewSlideEvents

/-!
# Endpoint probabilities, the marked event and the midpoint sum
-/

set_option autoImplicit false
namespace Paper.ReviewSlide.Box
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {L d K : ℕ} (B : Box L d K)

theorem scheduledInsideAll (σ : ℕ → Fin 4) (V P : Finset (Site L)) (d a n : ℕ) :
    ∀ e ∈ ReviewS8squareCyclic.forwardLayersPts σ V P d a n, e.1 ∈ V.image siteToPoint ∧
      e.2 ∈ V.image siteToPoint ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp he
  obtain ⟨h₁,h₂,h₃⟩ := ReviewS8squareCyclic.layerEdgesPts_in_growRegion (s := a+j+1) le_rfl hj
  have hs := image_subset_image (f := siteToPoint) (filter_subset
    (farFrom P (d-(a+j+1))) V)
  exact ⟨hs h₁,hs h₂,h₃⟩

def scheduledMiddle (σ : ℕ → Fin 4) (U S : Labels) := flowList B.points (B.scheduledHigh σ) (seedPts B.points U) S

theorem scheduledRestricted_exact (σ : ℕ → Fin 4) (U : Labels) :
    B.scheduledRestricted σ U = ∑ S ∈ B.points.powerset, B.scheduledMiddle σ U S *
      ((Coins.paths [] (B.scheduledLow σ) S).map fun b =>
        b.w * (4/5:ℝ)^Coins.changes (B.scheduledLow σ) b * (if B.reaches b.cur then 1 else 0)).sum := by
  have h : ∀ e ∈ (B.scheduledLow σ), e.1 ∈ B.points ∧ e.2 ∈ B.points := by
    intro e he
    have he' := scheduledInsideAll σ _ _ _ _ _ e (List.mem_reverse.mp he)
    exact ⟨he'.1,he'.2.1⟩
  unfold scheduledRestricted
  rw [B.scheduledSequence_split,flowList_append]
  exact Coins.restricted (B.scheduledLow σ) h _ B.reaches


theorem scheduledCost {σ : ℕ → Fin 4} (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K) (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    B.scheduledRestricted σ U ≤ B.scheduledMidpoint σ U * (4/5:ℝ)^((1/512:ℝ)*d*B.k) := by
  have hp : 0 ≤ B.scheduledMidpoint σ U := sum_nonneg fun S hS =>
    flowList_nonneg _ (fun R _ => seedPts_nonneg _ _ R) S hS
  refine (B.scheduledFraction hσ h U hu).trans (mul_le_mul_of_nonneg_left ?_ hp)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4/5),
    show (4:ℝ)/5 = (5/4)⁻¹ by norm_num,log_inv,exp_le_exp]
  have hd := h.hd
  have h₁ : (d:ℝ) ≤ 16 * ((d/8:ℕ):ℝ) := by exact_mod_cast (by omega : d ≤ 16*(d/8))
  unfold penalty
  linarith [mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 5/4)) (Nat.cast_nonneg (α := ℝ) B.k))]


theorem scheduledMidpoint_pos (σ : ℕ → Fin 4) (U : Labels) :
    0 < B.scheduledMidpoint σ U := by
  have he : ∀ e ∈ (B.scheduledHigh σ), e.1 ∈ B.points ∧ e.2 ∈ B.points := by
    intro e he
    have h := scheduledInsideAll σ _ _ _ _ _ e (List.mem_reverse.mp he)
    exact ⟨h.1,h.2.1⟩
  have hc := flowList_adjoint (B.scheduledHigh σ) he (seedPts B.points U) (fun _ => 1)
  simp only [mul_one] at hc
  unfold scheduledMidpoint
  rw [hc]
  refine sum_pos' (fun S _ => mul_nonneg (seedPts_nonneg _ _ S) (gate_mass_positive _ S).le) ?_
  refine ⟨∅,mem_powerset.mpr (empty_subset _),mul_pos ?_ (gate_mass_positive _ _)⟩
  rw [seedPts,if_pos (empty_subset _)]
  positivity



end
end Paper.ReviewSlide.Box
