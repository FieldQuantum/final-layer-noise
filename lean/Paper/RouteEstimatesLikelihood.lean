import Paper.RouteEstimatesBatch

/-!
# SM S9. A fresh readout mask and retained records on every draw

The observation includes the mask and the retained output of each
patch. The score uses the product of the patch likelihood ratios inside
the positive part. No positive lower bound on the proposal is required.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Distance

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Patch
open Paper.Circuit Paper.Sampler
noncomputable section

variable {R : Type} [DecidableEq R] [Fintype R] {V : R → Type}
  [∀ r, DecidableEq (V r)] [∀ r, Fintype (V r)] {L : ℕ} {γ : Rates V}

abbrev Record (V : R → Type) [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)] :=
  Σ S : Mask V, ∀ r, ↥(keep S r) → Bool

def draw (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L)
    (γ : Rates V) (w : ℕ) (a : Record V) :=
  masks γ a.1 * proposed gs loc (keep a.1) w a.2

def loss (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L)
    (w : ℕ) (a : Record V) :=
  max 0 (1 - ∏ r, marginalDist (bornProb (patchState gs r)) (keep a.1 r) (a.2 r) /
    proposal (bornProb (patchState gs r)) (loc r) (keep a.1 r) w (a.2 r))

theorem draw_nonneg (hγ : ∀ r i, γ r i ∈ Set.Icc (0 : ℝ) 1)
    (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L) (w : ℕ) (a : Record V) :
    0 ≤ draw gs loc γ w a :=
  mul_nonneg (masks_nonneg hγ a.1) (proposed_nonneg gs loc (keep a.1) w a.2)

theorem draw_sum (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L)
    (γ : Rates V) (w : ℕ) : ∑ a, draw gs loc γ w a = 1 := by
  simp only [Fintype.sum_sigma,draw,← mul_sum,proposed_sum,mul_one,masks_sum]

theorem loss_eq (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L)
    (w : ℕ) (a : Record V) :
    loss gs loc w a =
      shortfall (exactLaw gs (keep a.1)) (proposed gs loc (keep a.1) w) a.2 := by
  rw [loss,prod_div_distrib]
  rfl

theorem loss_mean (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L)
    (γ : Rates V) (w : ℕ) :
    mean (draw gs loc γ w) (loss gs loc w) = estimate gs loc γ w := by
  simp only [estimate,mean,Fintype.sum_sigma,draw,loss_eq,mul_assoc,← mul_sum]

theorem loss_tv (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L)
    (γ : Rates V) (w : ℕ) :
    mean (draw gs loc γ w) (loss gs loc w) =
      mean (masks γ) (fun S => FinalLayer.tv (exactLaw gs (keep S))
        (proposed gs loc (keep S) w)) := by
  simp only [loss_mean,estimate,conditional_mean]

end
end Paper.RouteEstimates.Distance
