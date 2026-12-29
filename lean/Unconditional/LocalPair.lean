import FinalLayer.LocalPair
import Unconditional.Rectangles

/-! An explicit chain from a measured marginal with one-copy local transfer data through the planar estimate to S4. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

variable {I : Type*} [DecidableEq I] [Fintype I] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {m : Ω → Finset I → ℝ} {i j : I}

structure RectangleInputs (ν : Measure Ω) (m : Ω → Finset I → ℝ) (i j : I)
    (N : ℕ) (B : Finset I → Labels) (X : Type) [DecidableEq X] where
  limit : ℕ
  loss : ℝ
  scale : 50*(3*(limit:ℝ)+49) ≤ loss
  inside : ∀ A, B A ⊆ grid N
  localize : ∀ W ⊆ grid N,
    ∃ (F : Finset I → Finset X) (U : Finset X) (J : Finset X → Prop),
      U.card ≤ limit*W.card ∧ (∀ A, F A ⊆ U) ∧
      (∀ A C, W ⊆ B (A ∪ C) ↔ J (F A ∪ F C)) ∧
      ∀ A ⊆ U, ∀ C ⊆ U, J (A ∪ C) → RectanglePattern ν m i j F (A,C) W limit loss

theorem joint_of_rectangles {N : ℕ} {B : Finset I → Labels} {X : Type} [DecidableEq X]
    (h : RectangleInputs ν m i j N B X) (hm : ∀ S, Statistic (fun u => m u S)) :
    Joint ν m i j (grid N) B (exp (-49)) := by
  apply joint_of_patterns (X := X) _ h.scale h.inside (cost_integrable hm i j)
  intro W hw
  obtain ⟨F,U,J,hc,hu,hj,hh⟩ := h.localize W hw
  exact ⟨F,U,J,hc,hu,hj,fun A ha C hc' hj' => assigned_rectangles (hh A ha C hc' hj')⟩

theorem local_pair {N R : ℕ} {B : Finset I → Labels} {X : Type} [DecidableEq X]
    {block : I → Point} {P : Labels} (L : BlockLayout block N R P B i j)
    (p : Ω → (I → Bool) → ℝ) (z : Ω → I → Bool)
    (hp : ∀ u y, 0 ≤ p u y)
    (hmi : Integrable (cellEntries p z i j mass) ν)
    (hn : (∫ u, cellEntries p z i j mass u ∂ν) = 1)
    (hf : ∀ u, LocalMoments block (walsh (p u)))
    (hm : ∀ S, Statistic (fun u => signedWalsh (p u) (z u) S))
    (h : RectangleInputs ν (fun u => signedWalsh (p u) (z u)) i j N B X) :
    pairMean ν p z i j ≤ 16*exp 1*((N:ℝ)^2 * exp (-(1:ℝ)*R) + exp (-(1:ℝ)*P.card)) := by
  have he : ∀ u y, 0 ≤ entry (p u) y := fun u y =>
    div_nonneg (mul_nonneg (by positivity) (hp u y)) (by norm_num)
  have hu : pairMean ν p z i j ≤ 1 := by
    apply le_trans _ hn.le
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall ?_) hmi (Filter.Eventually.of_forall ?_)
    · intro u
      dsimp only
      apply mul_nonneg _ (abs_nonneg _)
      unfold cellEntries mass
      exact add_nonneg (add_nonneg (add_nonneg (he _ _) (he _ _)) (he _ _)) (he _ _)
    · intro u
      dsimp only [cellEntries]
      exact weighted_le (he u _) (he u _) (he u _) (he u _)
  apply pair_of_joint L (fun u => signed_local (hf u) (z u)) (exp_pos _).le le_rfl
    (joint_of_rectangles h hm) (hw := fun u => four_values (p u) (z u) i j)
    (hp := fun u => ⟨he u _,he u _,he u _,he u _⟩) hu
  unfold pairMean cellEntries
  simp_rw [weighted_cov]

end
end FinalLayer.Repaired
