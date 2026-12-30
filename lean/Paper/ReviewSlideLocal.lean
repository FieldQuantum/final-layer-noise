import Paper.ReviewSlideProjection
import Paper.ReviewSlideRate

/-!
# Uniform local Haar suppression for variable cell counts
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

variable {L d K r : ℕ}

open Paper.SpecialUnitary

def boxCost (B : Box L d K) : ℝ :=
  exp (250000 * (1 + (B.b:ℝ) * d * log d) - (1/23040:ℝ) * d * B.k)

theorem Plan.product_le (P : Plan L d K r) (hd : threshold ≤ d) (M : Finset (Site L)) :
    P.projectedNorm M ≤ ∏ i, boxCost (P.box i) := by
  refine (P.exact_product M).trans (prod_le_prod (fun _ _ => (exp_pos _).le) ?_)
  intro i _
  exact exp_le_exp.mpr (exponent_le hd P.regime.small (P.box i).k (P.box i).b)

/-- A projected density is evaluated against the uniform law, even for a
proper subset of measured sites. -/
def familyL1 (B : Fin r → Box L d K) (M : Finset (Site L)) (p : (Site L → Bool) → ℝ) : ℝ :=
  ∫ z, |∑ S : Finset ↥M, if ∀ i, ∀ u ∈ (B i).cells,
      (∃ x ∈ S, siteCell L d K x.1 = u) ↔ u ∈ (B i).occupied
    then signedWalsh (Plan.subLaw M p) z S else 0| ∂unifBool ↥M

theorem Plan.projectionL1_eq (P : Plan L d K r) (M : Finset (Site L))
    (p : (Site L → Bool) → ℝ) :
    P.projectionL1 M p = familyL1 P.box M p := by
  unfold projectionL1 familyL1 series
  simp only [P.project_apply, List.mem_finRange, forall_const, Plan.accepts]

/-- A finite family of separated boxes, in the actual special-unitary
model with arbitrary fixed local output rotations. -/
theorem family_suppression (hd : threshold ≤ d) (hK : 1 ≤ K) (hs : 9*K^2 ≤ d)
    (hN : 1 ≤ Paper.ReviewSlide.count L d K)
    (B : Fin r → Box L d K)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    Integrable (fun S => familyL1 B M (measurement standard L d W S))
      (productHaar (Index standard L d)) ∧
    (∫ S, familyL1 B M (measurement standard L d W S) ∂productHaar (Index standard L d)) ≤
      ∏ i, boxCost (B i) := by
  let P : Plan L d K r := ⟨regime hd hK hs hN,B,hsep⟩
  obtain ⟨hi,he⟩ := P.physical_projection M W
  simp only [P.projectionL1_eq] at hi he
  exact ⟨hi,he.le.trans (P.product_le hd M)⟩

/-- The same statement for the unitary model used by the Pauli proof. -/
theorem family_unitary (hd : threshold ≤ d) (hK : 1 ≤ K) (hs : 9*K^2 ≤ d)
    (hN : 1 ≤ Paper.ReviewSlide.count L d K)
    (B : Fin r → Box L d K)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) :
    Integrable (fun U => familyL1 B M (circuitBorn L d U))
      (circuitHaar (Fin (circuitEdges L d).length)) ∧
    (∫ U, familyL1 B M (circuitBorn L d U) ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
      ∏ i, boxCost (B i) := by
  let P : Plan L d K r := ⟨regime hd hK hs hN,B,hsep⟩
  obtain ⟨hi,he⟩ := P.averaged_projection M
  simp only [P.projectionL1_eq] at hi he
  exact ⟨hi,he.le.trans (P.product_le hd M)⟩

def boxL1 (B : Box L d K) (M : Finset (Site L)) (p : (Site L → Bool) → ℝ) : ℝ :=
  ∫ z, |series (cellTests (signedWalsh (Plan.subLaw M p))
    (cellTestList L d K M B.cells B.occupied)) z| ∂unifBool ↥M

theorem boxL1_eq (B : Box L d K) (M : Finset (Site L)) (p : (Site L → Bool) → ℝ) :
    boxL1 B M p = familyL1 (fun _ : Fin 1 => B) M p := by
  unfold boxL1 familyL1 series
  simp only [cellTests_eval_iff, forall_const]

/-- Local suppression for a single box. In particular, when no occupied
cell touches an artificial side, the positive term is independent of its area. -/
theorem local_suppression (hd : threshold ≤ d) (hK : 1 ≤ K) (hs : 9*K^2 ≤ d)
    (hN : 1 ≤ Paper.ReviewSlide.count L d K)
    (B : Box L d K) (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    (∫ S, boxL1 B M (measurement standard L d W S) ∂productHaar (Index standard L d)) ≤
      exp (250000 * (1 + (B.b:ℝ) * d * log d) - (1/23040:ℝ) * d * B.k) := by
  have h := (family_suppression hd hK hs hN (fun _ : Fin 1 => B)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) M W).2
  simpa only [boxL1_eq, boxCost, prod_const, card_univ, Fintype.card_fin, pow_one] using h


end
end Paper.ReviewSlide
