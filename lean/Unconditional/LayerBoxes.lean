import Unconditional.LocalPair
import Unconditional.LayerInput

/-! Layer-level inputs for every assigned rectangle. This interface
exposes the moment and geometric hypotheses that feed the sampling
theorem, including the arbitrary joint conditional state. -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real MeasureTheory
noncomputable section

inductive LayerEndpoint {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (g : Ω → ℝ) (C r : ℕ) (loss : ℝ) : Prop
  | records {I U J : Type} [MeasurableSpace U]
    [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {μ : Measure U} [IsProbabilityMeasure μ]
    {m : Ω → Finset I → ℝ} {b : U → Finset J → ℝ}
    {i j : I}
    (h : FlipLaw ν m) (hc : FlipLaw μ b)
    (xs : List (Finset I × Bool)) (hx : xs.length ≤ C)
    (hi : Integrable g ν) (hg : corner (cellTests m xs) i j g)
    (disintegrate : avgNorm ν m = avgNorm μ b)
    (layers : LayerInput r loss (∑ S, ∫ u, (b u S)^2 ∂μ)) :
    LayerEndpoint ν g C r loss

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem endpoint_record {g : Ω → ℝ} {C r : ℕ} {loss : ℝ}
    (H : LayerEndpoint ν g C r loss) : LocalProjection ν g C r loss := by
  cases H with
  | records h hc xs hx hi hg hd layers => exact local_from_layers h hc xs hx hi hg hd layers

variable {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]

def LayerPattern (ν : Measure Ω) [IsProbabilityMeasure ν] (m : Ω → Finset I → ℝ) (i j : I)
    (F : Finset I → Finset X) (t : Finset X × Finset X) (W : Labels) (L : ℕ) (loss : ℝ) :=
  ∃ A : Labels, ∀ T ⊆ W, separated 5 T →
    LayerEndpoint ν (value m F t.1 (fun _ => 1)) (L*W.card) (T ∩ A).card loss ∧
    LayerEndpoint ν (value m F t.1 (walshSign j)) (L*W.card) (T ∩ A).card loss ∧
    LayerEndpoint ν (value m F t.2 (walshSign i)) (L*W.card) (T \ A).card loss ∧
    LayerEndpoint ν (value m F t.2 (fun S => walshSign i S * walshSign j S))
      (L*W.card) (T \ A).card loss

structure LayerBoxes (ν : Measure Ω) [IsProbabilityMeasure ν] (m : Ω → Finset I → ℝ) (i j : I)
    (N : ℕ) (B : Finset I → Labels) (X : Type) [DecidableEq X] where
  limit : ℕ
  loss : ℝ
  scale : 50*(3*(limit:ℝ)+49) ≤ loss
  inside : ∀ A, B A ⊆ grid N
  localize : ∀ W ⊆ grid N,
    ∃ (F : Finset I → Finset X) (U : Finset X) (J : Finset X → Prop),
      U.card ≤ limit*W.card ∧ (∀ A, F A ⊆ U) ∧
      (∀ A C, W ⊆ B (A ∪ C) ↔ J (F A ∪ F C)) ∧
      ∀ A ⊆ U, ∀ C ⊆ U, J (A ∪ C) → LayerPattern ν m i j F (A,C) W limit loss

def layer_boxes {N : ℕ} {B : Finset I → Labels} {m : Ω → Finset I → ℝ} {i j : I}
    (h : LayerBoxes ν m i j N B X) : RectangleInputs ν m i j N B X where
  limit := h.limit
  loss := h.loss
  scale := h.scale
  inside := h.inside
  localize := by
    intro W hw
    obtain ⟨F,U,J,hu,hF,hJ,hL⟩ := h.localize W hw
    refine ⟨F,U,J,hu,hF,hJ,?_⟩
    intro A ha C hc hAC
    obtain ⟨D,hD⟩ := hL A ha C hc hAC
    refine ⟨D,?_⟩
    intro T ht hs
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hD T ht hs
    exact ⟨endpoint_record h₁,endpoint_record h₂,endpoint_record h₃,endpoint_record h₄⟩

end
end FinalLayer.Repaired
