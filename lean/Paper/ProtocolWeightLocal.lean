import Paper.ProtocolWeightTranspose

/-!
# SM S9. Marginal XEB score at one cut

The local term in the product of scores uses one total weight and
all shots for that patch at that cut. The expectation can be computed
by integrating out the streams at the other cuts.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Plan

open Finset Paper.Circuit Paper.ObservableMean Paper.Empirical Paper.RouteEstimates
noncomputable section

variable {V X D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
  [Fintype D] [DecidableEq D] {m : D → ℕ}
  (P : Plan X) {K : X → D → (V → Bool) → ℝ}

def localXEB (m : D → ℕ) (d : D) (p : (V → Bool) → ℝ)
    {B : ℕ} (t : Fin B → X) (y : Fin (m d) → V → Bool) :=
  P.W t * xeb (Fintype.card V) p y

theorem local_mean (sk : ∀ x d, ∑ y, K x d y = 1) (B : ℕ) (m : D → ℕ)
    (d : D) (p : (V → Bool) → ℝ) :
    mean (P.cache B) (fun t =>
      mean (iid (P.shot K t d)) (P.localXEB m d p t)) =
    mean (P.outputs B m K) (P.sampleXEB B m d p) := by
  unfold outputs Batch.run sampleXEB
  rw [joint_mean (P.cache B) (fun t => streams m (P.shot K t)) (fun t a => P.W t * xeb (Fintype.card V) p (a d))]
  refine congrArg (mean _) (funext fun t => ?_)
  exact (product_coordinate (p := fun i => iid (P.shot K t i))
    (fun i => iid_sum (P.shot_sum sk t i) (m i)) d (P.localXEB m d p t)).symm

end
end Paper.ProtocolWeight.Plan
