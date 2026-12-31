import Paper.ReleasePatchVariation

/-!
# SM S10. Noise-averaged patch laws and comparison with external data

First verify that the two full output laws are distributions. The upper
bound averages over both the trajectory and its mask. Comparing either
law with a third distribution requires a separate discrepancy term.
-/

set_option autoImplicit false
namespace Paper.ReleasePatch

open Finset FinalLayer Paper.Circuit Paper.Empirical.Patch Paper.ObservableMean
noncomputable section

/-- A finite, real-valued probability mass function. -/
def Normalized {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

theorem Normalized.push {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ}
    (hp : Normalized p) {K : X → Y → ℝ} (hK : ∀ x, Normalized (K x)) :
    Normalized (FinalLayer.push p K) := by
  refine ⟨fun y => sum_nonneg fun x _ => mul_nonneg (hp.1 x) ((hK x).1 y),?_⟩
  unfold FinalLayer.push
  rw [sum_comm]
  simp only [← mul_sum,fun x => (hK x).2,mul_one,hp.2]

variable {R : Type} [Fintype R] [DecidableEq R] {V : R → Type}
  [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] {L M : ℕ}

/-- Both mask mixtures use the same fault record law. No independence
restriction is placed on the coordinates of a fault trajectory. -/
theorem averaged_laws {Ω : Type} [Fintype Ω] {u : Ω → ℝ} (hu : Normalized u)
    (gs : Ω → List (Instruction V)) (loc : ∀ r, V r ↪ Site L) (w : ℕ)
    {γ q : Rates V} (hγ : ∀ r i, γ r i ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ r i, q r i ∈ Set.Icc (0 : ℝ) 1) :
    let P := push u (fun a => target (gs a) γ q)
    let Q := push u (fun a => sample (gs a) loc γ q w)
    Normalized P ∧ Normalized Q ∧ tv P Q ≤ mean u (fun a => estimate (gs a) loc γ w) := by
  have hs : Normalized (masks γ) := ⟨masks_nonneg hγ,masks_sum γ⟩
  have hr (S : Mask V) (x) : Normalized (restore q S x) :=
    ⟨(restore_stochastic hq S).1 x,(restore_stochastic hq S).2 x⟩
  intro P Q
  refine ⟨hu.push ?_,hu.push ?_,?_⟩
  · intro a
    rw [target_eq]
    refine hs.push fun S => Normalized.push ?_ (hr S)
    exact ⟨exact_nonneg _ _,exact_sum _ _⟩
  · intro a
    refine hs.push fun S => Normalized.push ?_ (hr S)
    exact ⟨proposed_nonneg _ _ _ _,proposed_sum _ _ _ _⟩
  · exact (tv_mix hu.1 _ _).trans (sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (estimate_mask hγ hq (gs a) loc w) (hu.1 a))

/-- The external law H enters only through its own distance from the
model P. A batch from H here means independent joint strings. No claim
is made about how archived strings were generated. -/
theorem external_comparison (gs : List (Instruction V)) (hm : 0 < M)
    {P Q H : Outcome V → ℝ} (hQ : Normalized Q) (hH : Normalized H)
    {ε : ℝ} (he : tv P Q ≤ ε) :
    |tv H Q - tv H P| ≤ ε ∧
    |mean (iid Q) (scores (M := M) gs) - mean (iid H) (scores (M := M) gs)| ≤
      scale V * (ε + tv H P) := by
  have e (a b : Outcome V → ℝ) : tv a b = tv b a := by
    simp only [tv,fun x => abs_sub_comm (a x) (b x)]
  have h : tv H Q ≤ ε + tv H P := by linarith only [tv_triangle H P Q,he]
  constructor
  · rw [abs_le]
    constructor <;> linarith only [h,tv_triangle H Q P,e Q P,he]
  · refine (expected_scores gs hm hQ.1 hQ.2 hH.1 hH.2).trans ?_
    rw [e Q H]
    exact mul_le_mul_of_nonneg_left h (by unfold scale; positivity)

end
end Paper.ReleasePatch
