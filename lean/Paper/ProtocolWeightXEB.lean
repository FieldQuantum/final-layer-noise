import Paper.ProtocolWeightOutput

/-!
# SM S9. The sampled linear XEB statistic including its constant term

The realized list weight multiplies the whole patch score, including
the subtraction of one. Independent patch runs give the product of
the corrected scores before averaging across circuits.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Conditional
open Paper.Empirical.Calibration Paper.RouteEstimates FinalLayer
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D] {m : D → ℕ} {B : ℕ}

namespace Plan

variable {X V : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  (P : Plan X) {K : X → D → (V → Bool) → ℝ}

def sampleXEB (B : ℕ) (m : D → ℕ) (d : D) (p : (V → Bool) → ℝ)
    (a : (Fin B → X) × Records m (V → Bool)) :=
  P.W a.1 * xeb (Fintype.card V) p (a.2 d)

omit [Fintype D] [DecidableEq D] [DecidableEq V] in
theorem sampleXEB_eq (B : ℕ) (d : D) (hm : 0 < m d) (p : (V → Bool) → ℝ) :
    P.sampleXEB B m d p = Batch.report P.W m d (fun _ => linear p) := by
  funext a
  exact congrArg (P.W a.1 * ·) (linear_batch p hm (a.2 d)).symm

theorem xeb_mean (sk : ∀ x d, ∑ y, K x d y = 1)
    (hB : 0 < B) (d : D) (hm : 0 < m d) (p : (V → Bool) → ℝ)
    (he : ∀ x ∈ P.H, K x d = K P.z d) :
    mean (P.outputs B m K) (P.sampleXEB B m d p) =
      score (Fintype.card V) p (push P.p (fun x => K x d)) := by
  rw [P.sampleXEB_eq B d hm,P.outputs_mean sk hB d hm _ he,score_mix P.total]
  simp_rw [fun x => linear_mean p (sk x d)]

end Plan

variable {R : Type} [Fintype R] [DecidableEq R] {X V : R → Type}
  [∀ r, Fintype (X r)] [∀ r, DecidableEq (X r)]
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  (P : ∀ r, Plan (X r)) {K : ∀ r, X r → D → (V r → Bool) → ℝ}

theorem product_xeb (sk : ∀ r x d, ∑ y, K r x d y = 1)
    (hB : 0 < B) (d : D) (hm : 0 < m d) (p : ∀ r, (V r → Bool) → ℝ)
    (he : ∀ r x, x ∈ (P r).H → K r x d = K r (P r).z d) :
    mean (product (fun r => (P r).outputs B m (K r)))
        (fun a => ∏ r, (P r).sampleXEB B m d (p r) (a r)) =
      ∏ r, score (Fintype.card (V r)) (p r) (push (P r).p (fun x => K r x d)) := by
  refine (independent_product (fun r => (P r).outputs B m (K r))
    (fun r => (P r).sampleXEB B m d (p r))).trans ?_
  exact prod_congr rfl fun r _ => (P r).xeb_mean (sk r) hB d hm (p r) (he r)

end
end Paper.ProtocolWeight
