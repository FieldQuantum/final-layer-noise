import Paper.ReviewS8squareCyclicSharp
import Paper.ReviewS8squareCyclicOrder

/-!
# S3 suppression at the original fourth-root scale for all cyclic orders
-/

set_option autoImplicit false
namespace Paper.ReviewS8squareCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section


open Paper.SpecialUnitary
variable {σ : ℕ → Fin 4} {L d r : ℕ}

/-- The joint special-unitary average at the manuscript's fourth-root scale.
The middle term uses the exact idle and constrained swap weights. The final
inequality uses the sharp midpoint recurrence and the pathwise charge bound. -/
theorem fourth_root_family (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (hN : 1 ≤ N_of_Ld L d) (B : Fin r → Box L d (K_of_d d))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    Integrable (fun S => familyL1 B M (measurement σ L d W S))
      (productHaar (Index σ L d)) ∧
    (∫ S, familyL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
      ∏ i, (B i).scheduledAmplitude σ ∧
    (∏ i, (B i).scheduledAmplitude σ) ≤ ∏ i, boxCost (B i) := by
  have hK := K_of_d_pos (le_trans (by decide) (depth_large hd))
  let T : ReviewSlideCyclic.Setup σ L d (K_of_d d) r :=
    ⟨⟨regime hd hK (quarter_sized hd) hN,B,hsep⟩,hσ⟩
  obtain ⟨hi,he⟩ := T.physical_mass M W
  exact ⟨hi,he,prod_le_prod (fun i _ => ReviewSlideCyclic.amplitude_nonneg (B i) σ)
    fun i _ => sharp_amplitude hσ hd T.plan.regime (B i)⟩

/-- For one rectangle, the box's own nonempty row interval guarantees a
nonempty tiling. No extra inequality about the number of cells is assumed. -/
theorem fourth_root_local (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (B : Box L d (K_of_d d)) (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    (∫ S, boxL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
      exp (250000 * (1 + (B.b:ℝ) * d * log d) - (1/23040:ℝ) * d * B.k) := by
  have hN : 1 ≤ N_of_Ld L d := by
    have h : B.lastRow < N_of_Ld L d * K_of_d d := B.hrM
    by_contra hn
    rw [show N_of_Ld L d = 0 by omega,zero_mul] at h
    omega
  obtain ⟨_,h₁,h₂⟩ := fourth_root_family hσ hd hN (fun _ : Fin 1 => B)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) M W
  simpa only [boxL1_eq,boxCost,prod_const,card_univ,Fintype.card_fin,pow_one] using h₁.trans h₂


end
end Paper.ReviewS8squareCyclic
