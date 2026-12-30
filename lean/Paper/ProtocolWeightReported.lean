import Paper.ProtocolWeightCoupled

/-!
# SM S9. Marginal law of the jointly reported bits

Conditional on the cached lists, the reported outputs factor over
patches. This follows by summing over replacement masks, retained
outcomes and individual branch selections.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Coupled

open Finset Paper.Circuit Paper.ObservableMean Paper.Empirical.Patch
open Paper.RouteEstimates Paper.RouteEstimates.Sycamore Paper.RouteEstimates.Distance
open Paper.ProtocolWeight.Multi FinalLayer
noncomputable section

variable {L B : ℕ} {R : Type} [Fintype R] [DecidableEq R] {V : R → Type}
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]

theorem record_bits (gs : List (Instruction V)) (loc : ∀ r, V r ↪ Site L)
    (w : ℕ) (γ q : Rates V) (y : Outcome V) :
    (∑ a : Record V, draw gs loc γ w a * restore q a.1 a.2 y) =
      ∏ r, output (bornProb (patchState gs r)) (loc r) w (γ r) (q r) (y r) := by
  rw [Fintype.sum_sigma]
  unfold output push
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun S _ => ?_
  simp only [draw,mul_assoc,← mul_sum]
  rw [prod_mul_distrib,Fintype.prod_sum]
  exact congrArg (masks γ S * ·) (sum_congr rfl fun z _ => prod_mul_distrib.symm)

variable {I : R → Type} [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]
  (M : ∀ r, Device (A r)) (G : ∀ r, Schedule (A r) (M r).layer (V r))
  (loc : ∀ r, V r ↪ Site L) (w : ℕ) (γ q : Rates V)

def marginal (t : Lists A B) (d : Fin 41) (r : R) :=
  (M r).plan.shot ((M r).kernel (G r) (loc r) w (γ r) (q r)) (t r) d

theorem bits (t : Lists A B) (d : Fin 41) (y : Outcome V) :
    (∑ a, shot M G loc w γ q t d (a,y)) = ∏ r, marginal M G loc w γ q t d r (y r) := by
  rw [Fintype.sum_prod_type]
  simp only [shot,Likelihood.shot,joint,mul_assoc,← mul_sum,record_bits]
  unfold marginal Plan.shot push
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [prod_mul_distrib]
  refine congrArg (choose (plans M) t b * ·) (prod_congr rfl fun r _ => ?_)
  rw [patch_atCut]
  rfl

theorem bits_mean (t : Lists A B) (d : Fin 41) (f : Outcome V → ℝ) :
    mean (shot M G loc w γ q t d) (fun a => f a.2) =
      mean (fun y => ∏ r, marginal M G loc w γ q t d r (y r)) f := by
  rw [mean,Fintype.sum_prod_type,sum_comm,mean]
  exact sum_congr rfl fun y _ => by dsimp only; rw [← sum_mul,bits]

end
end Paper.ProtocolWeight.Coupled
