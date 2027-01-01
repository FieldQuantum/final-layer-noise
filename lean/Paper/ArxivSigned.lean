import Paper.ArxivPartition

/-!
# SM S3, signed determinant expansion

The four choices per cell are summed as real Walsh multipliers. The triangle
inequality is applied only after collecting the full signed determinant for
each joint pattern. The integrability comes from the circuit flip law.
-/

set_option autoImplicit false
namespace Paper.ArxivJoint
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.RouteRectangles
open Paper.CycleCircuit.WalshCost (cost root D exterior root_integrable)
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {α : Type*}
variable {L d : ℕ} {σ : ℕ → Fin 4} {M : Finset (Site L)}

/-- Linearity of the ordered determinant at a fixed realization. -/
theorem determinant_sum (m : Finset I → ℝ) (i j : I) (A : Finset α)
    (g : SupportPair I → ℝ) (f : α → SupportPair I → ℝ)
    (h : ∀ p, g p = ∑ a ∈ A, f a p) :
    D m i j g = ∑ a ∈ A, D m i j (f a) := by
  unfold D
  simp_rw [h, sum_mul]
  rw [sum_comm]

theorem physical_sum (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (i j : ↥M) (A : Finset α)
    (g : SupportPair ↥M → ℝ) (f : α → SupportPair ↥M → ℝ)
    (h : ∀ p, g p = ∑ a ∈ A, f a p) :
    Lcost σ d R M i j g ≤ ∑ a ∈ A, Lcost σ d R M i j (f a) := by
  have hi (w : SupportPair ↥M → ℝ) :=
    root_integrable (flip σ d M) (signs σ d M) i j w
  simp_rw [(Lcost_eq hσ hL hd R i j _).2,cost]
  have hs : ∀ a ∈ A, Integrable (root (coefficients σ d M) Prod.snd i j (f a))
      (ShellCut.flipMeasure σ L d M) := fun a _ => hi (f a)
  rw [← integral_finset_sum A hs]
  refine integral_mono (hi g) (integrable_finset_sum A hs) fun u => ?_
  simp only [root,determinant_sum _ i j A g f h]
  exact root_sum A _

theorem sum_patterns (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (i j : ↥M) (K : ℕ) (W : Labels) :
    let n := ReviewSlide.count L d K
    let V := region n K W
    Lcost σ d R M i j (prescribed d K W) ≤
      ∑ t ∈ patterns n K W V, Lcost σ d R M i j
        (fun p => if mask d K V p = t then 1 else 0) := by
  intro n V
  exact physical_sum hσ hL hd R i j _ _ _ (partition d K W)

end
end Paper.ArxivJoint
