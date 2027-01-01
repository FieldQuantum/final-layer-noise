import Paper.ProtocolWeightBatch

/-!
# SM S9. Fresh output draws from a normalized patch mixture

Selecting a branch and sampling its output produces a mixture
conditional on the list. The total weight multiplies the entire
sample mean. Its expectation equals the original full-depth mean
for every cut whose output law agrees on H.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Plan

open Finset Paper.ObservableMean Paper.RouteEstimates FinalLayer
noncomputable section

variable {X D Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype D] [DecidableEq D]
  (P : Plan X) {B : ℕ} {m : D → ℕ} {K : X → D → Y → ℝ}

def shot (K : X → D → Y → ℝ) (t : Fin B → X) (d : D) :=
  push (P.prob t) (fun b => K (P.select t b) d)

def outputs (B : ℕ) (m : D → ℕ) (K : X → D → Y → ℝ) :=
  Batch.run (P.cache B) m (P.shot K)

omit [Fintype D] [DecidableEq D] [Fintype Y] in
theorem shot_nonneg (hk : ∀ x d y, 0 ≤ K x d y) (t : Fin B → X) (d : D) (y : Y) :
    0 ≤ P.shot K t d y := by
  unfold shot push
  exact sum_nonneg fun b _ => mul_nonneg (P.prob_nonneg t b) (hk (P.select t b) d y)

omit [Fintype D] [DecidableEq D] in
theorem shot_mean (K : X → D → Y → ℝ) (t : Fin B → X) (d : D) (f : Y → ℝ) :
    mean (P.shot K t d) f =
      mean (P.prob t) (fun b => mean (K (P.select t b) d) f) := by
  simp only [mean,shot,push,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

omit [Fintype D] [DecidableEq D] in
theorem shot_sum (sk : ∀ x d, ∑ y, K x d y = 1) (t : Fin B → X) (d : D) :
    ∑ y, P.shot K t d y = 1 := by
  simpa only [mean,mul_one,sk,P.prob_sum] using P.shot_mean K t d (fun _ => 1)

theorem outputs_normalized (hk : ∀ x d y, 0 ≤ K x d y)
    (sk : ∀ x d, ∑ y, K x d y = 1) (B : ℕ) (m : D → ℕ) :
    (∀ a, 0 ≤ P.outputs B m K a) ∧ (∑ a, P.outputs B m K a) = 1 :=
  ⟨Batch.nonneg P.cache_nonneg (P.shot_nonneg hk) m,
   Batch.normalized (P.cache_sum B) (P.shot_sum sk) m⟩

theorem outputs_mean (sk : ∀ x d, ∑ y, K x d y = 1)
    (hB : 0 < B) (d : D) (hm : 0 < m d) (f : Y → ℝ)
    (he : ∀ x ∈ P.H, K x d = K P.z d) :
    mean (P.outputs B m K) (Batch.report P.W m d (fun _ => f)) =
      mean P.p (fun x => mean (K x d) f) := by
  rw [outputs,Batch.expectation _ (P.shot_sum sk) _ d hm]
  simp_rw [P.shot_mean]
  exact P.unbiased hB (fun x => mean (K x d) f)
    (fun x hx => congrArg (fun u => mean u f) (he x hx))

end
end Paper.ProtocolWeight.Plan
