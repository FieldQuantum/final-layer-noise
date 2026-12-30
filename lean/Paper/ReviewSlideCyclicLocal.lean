import Paper.ReviewSlideCyclicProjection
import Paper.ReviewSlideCyclicInput
import Paper.ReviewSlideCyclicSupport
import Paper.ReviewSlideBoundary
import Paper.ReviewS8squareCyclicGeometry

/-!
# Uniform S3 estimates for every cyclic order of the four matchings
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

open Paper.SpecialUnitary Filter Asymptotics

theorem amplitude_le (hσ : DepthGeometry.Cyclic σ) (B : Box L d K) (h : Regime L d K)
    (hd : threshold ≤ d) : B.scheduledAmplitude σ ≤ boxCost B := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [amplitude_sq,sq (exp _),←exp_add]
  have hJ : (((B.scheduledJ σ).card):ℝ) ≤ idleBound B.b d := by
    exact_mod_cast B.scheduledJ_le hσ h
  refine (mul_le_mul_of_nonneg_left (B.scheduledRestricted_le hσ h _ (B.scheduledSupport_sub σ))
    (by positivity : (0:ℝ) ≤ 2^(B.scheduledJ σ).card)).trans ?_
  rw [show (2:ℝ)^(B.scheduledJ σ).card = exp (((B.scheduledJ σ).card:ℝ)*log 2) by
    rw [exp_nat_mul,exp_log (by norm_num)],←exp_add,exp_le_exp]
  linarith [exponent_le hd h.small B.k B.b,
    mul_le_mul_of_nonneg_right hJ (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem Setup.product_le (S : Setup σ L d K r) (hd : threshold ≤ d) (M : Finset (Site L)) :
    S.projectedNorm M ≤ ∏ i, boxCost (S.plan.box i) :=
  (S.amplitude_product M).trans (prod_le_prod
    (fun _ _ => amplitude_nonneg _ _) fun i _ => amplitude_le S.cyclic (S.plan.box i) S.plan.regime hd)

/-- The full bound before and after replacing restricted masses by
uniform costs. The same fixed order and final phase apply in every box. -/
theorem physical_family (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d) (hK : 1 ≤ K) (hs : 9*K^2 ≤ d)
    (hN : 1 ≤ Paper.ReviewSlide.count L d K)
    (B : Fin r → Box L d K)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    Integrable (fun S => familyL1 B M (measurement σ L d W S))
      (productHaar (Index σ L d)) ∧
    (∫ S, familyL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
      ∏ i, (B i).scheduledAmplitude σ ∧
    (∏ i, (B i).scheduledAmplitude σ) ≤ ∏ i, boxCost (B i) := by
  let S : Setup σ L d K r := ⟨⟨regime hd hK hs hN,B,hsep⟩,hσ⟩
  obtain ⟨hi,he⟩ := S.physical_mass M W
  exact ⟨hi,he,prod_le_prod (fun i _ => amplitude_nonneg (B i) σ)
    fun i _ => amplitude_le hσ (B i) S.plan.regime hd⟩

theorem family_suppression (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d) (hK : 1 ≤ K) (hs : 9*K^2 ≤ d)
    (hN : 1 ≤ Paper.ReviewSlide.count L d K)
    (B : Fin r → Box L d K)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    Integrable (fun S => familyL1 B M (measurement σ L d W S))
      (productHaar (Index σ L d)) ∧
    (∫ S, familyL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
      ∏ i, boxCost (B i) := by
  obtain ⟨hi,he,hb⟩ := physical_family hσ hd hK hs hN B hsep M W
  exact ⟨hi,he.trans hb⟩

/-- The same statement for the unitary model used by the Pauli proof. -/
theorem family_unitary (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d) (hK : 1 ≤ K) (hs : 9*K^2 ≤ d)
    (hN : 1 ≤ Paper.ReviewSlide.count L d K)
    (B : Fin r → Box L d K)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) :
    Integrable (fun U => familyL1 B M (born σ L d U))
      (circuitHaar (Index σ L d)) ∧
    (∫ U, familyL1 B M (born σ L d U) ∂circuitHaar (Index σ L d)) ≤
      ∏ i, boxCost (B i) := by
  let S : Setup σ L d K r := ⟨⟨regime hd hK hs hN,B,hsep⟩,hσ⟩
  obtain ⟨hi,he⟩ := S.averaged_projection M
  simp only [S.plan.projectionL1_eq] at hi he
  exact ⟨hi,he.le.trans (S.product_le hd M)⟩

/-- Local suppression for a single box. In particular, when no occupied
cell touches an artificial side, the positive term is independent of its area. -/
theorem local_suppression (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d) (hK : 1 ≤ K) (hs : 9*K^2 ≤ d)
    (hN : 1 ≤ Paper.ReviewSlide.count L d K)
    (B : Box L d K) (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    (∫ S, boxL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
      exp (250000 * (1 + (B.b:ℝ) * d * log d) - (1/23040:ℝ) * d * B.k) := by
  have h := (family_suppression hσ hd hK hs hN (fun _ : Fin 1 => B)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) M W).2
  simpa only [boxL1_eq, boxCost, prod_const, card_univ, Fintype.card_fin, pow_one] using h


theorem no_boundary (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d) (hK : 1 ≤ K) (hs : 9*K^2 ≤ d)
    (hN : 1 ≤ Paper.ReviewSlide.count L d K)
    (B : Box L d K) (hb : B.b = 0)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    (∫ S, boxL1 B M (measurement σ L d W S) ∂productHaar (Index σ L d)) ≤
      exp 250000 * exp (-(1/23040:ℝ) * d * B.k) := by
  rw [← exp_add]
  refine (local_suppression hσ hd hK hs hN B M W).trans ?_
  apply exp_le_exp.mpr
  rw [hb]
  push_cast
  linarith

theorem physical_boundary_decay {l t w : ℕ → ℕ} (B : ∀ n, Box (l n) (t n) (w n))
    (ht : Tendsto t atTop atTop)
    (hb : (fun n => ((B n).b:ℝ) * log (t n)) =o[atTop] (fun n => ((B n).k:ℝ)))
    (hw : ∀ᶠ n in atTop, 1 ≤ w n ∧ 9*(w n)^2 ≤ t n ∧
      1 ≤ Paper.ReviewSlide.count (l n) (t n) (w n)) :
    ∀ᶠ n in atTop, ∀ σ, DepthGeometry.Cyclic σ →
      ∀ (M : Finset (Site (l n))) (W : Site (l n) → Gate Qubit),
      (∫ S, boxL1 (B n) M (measurement σ (l n) (t n) W S)
        ∂productHaar (Index σ (l n) (t n))) ≤
        exp (-(1/92160:ℝ)*t n*(B n).k) := by
  filter_upwards [ht.eventually (eventually_ge_atTop threshold),hw,boundary_decay B ht hb]
    with n hd h hdecay σ hσ M W
  exact (local_suppression hσ hd h.1 h.2.1 h.2.2 (B n) M W).trans hdecay

end
end Paper.ReviewSlideCyclic
