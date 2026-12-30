import Paper.RouteEstimatesPrefix
import Paper.EmpiricalWeakSingleton

/-!
# SM S9. Sampled linear XEB at a fixed circuit prefix

The score always uses the ideal probabilities. Its sampling distribution
can depend on every earlier fault and includes the sliding window,
a fresh mask, and the replacement bits. For Sycamore the symmetric
flip rate is 0.013, so the fair replacement probability is 0.026.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional Paper.Empirical.Calibration Paper.Empirical.Patch
open Paper.Circuit (Site)
open FinalLayer (push)
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}

def linear (P : (V → Bool) → ℝ) (y : V → Bool) := (2:ℝ)^Fintype.card V * P y - 1

omit [DecidableEq V] in
theorem linear_batch {M : ℕ} (P : (V → Bool) → ℝ) (hm : 0 < M)
    (ys : Fin M → V → Bool) :
    empirical (linear P) ys = xeb (Fintype.card V) P ys := by
  simp only [linear,empirical,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,xeb]
  have hn : (M : ℝ) ≠ 0 := by positivity
  field_simp

theorem linear_mean (P : (V → Bool) → ℝ) {Q : (V → Bool) → ℝ} (sq : ∑ y, Q y = 1) :
    mean Q (linear P) = score (Fintype.card V) P Q :=
  (exact_average _ _ _ sq).symm

theorem fair_nonneg {P : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0:ℝ) 1) (e : V ↪ Site L) (w : ℕ) (y : V → Bool) :
    0 ≤ fairProposal δ P e w y :=
  sum_nonneg fun S _ => mul_nonneg (weight_nonneg (fun _ => hδ) S)
    (sum_nonneg fun z _ => mul_nonneg (proposal_nonneg hp e _ w z)
      ((fill_stochastic (q := fun _ : V => 1/2) (fun _ => by norm_num) S).1 z y))

theorem fair_sum {P : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1)
    (δ : ℝ) (e : V ↪ Site L) (w : ℕ) : ∑ y, fairProposal δ P e w y = 1 := by
  have h (S : Finset V) :
      ∑ y, push (proposal P e (univ \ S) w) (fill (fun _ => 1/2) S) y = 1 := by
    unfold push
    rw [sum_comm]
    simp only [← mul_sum,(fill_stochastic (q := fun _ : V => 1/2)
      (fun _ => by norm_num) S).2,mul_one,proposal_sum hp sp]
  rw [fairProposal]
  simp only [push] at h ⊢
  rw [sum_comm]
  refine Eq.trans ?_ (weight_sum (fun _ : V => δ))
  exact sum_congr rfl fun S _ => by rw [← mul_sum,h S,mul_one]

variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

def fourXEB (p : X → ℝ) (z : X) (m : D → ℕ) (d : D) (P : (V → Bool) → ℝ)
    (r : Four X (Records m (V → Bool))) :=
  p z * xeb (Fintype.card V) P (r.1 d) +
    (1-p z) * ((∑ j, xeb (Fintype.card V) P ((r.2 j).2 d)) / 4)

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [DecidableEq V] in
theorem fourXEB_eq (p : X → ℝ) (z : X) {m : D → ℕ} (d : D) (hm : 0 < m d)
    (P : (V → Bool) → ℝ) :
    fourXEB p z m d P = statistic p z m d (linear P) := by
  funext r
  simp only [fourXEB,statistic,four,combine,observe,linear_batch P hm]
  simp only [empirical,Nat.cast_ofNat,linear_batch P hm]

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [DecidableEq V] in
theorem replayXEB_eq {m : D → ℕ} (d : D) (hm : 0 < m d) (P : (V → Bool) → ℝ) :
    (fun r : Replay X m (V → Bool) => xeb (Fintype.card V) P (r.2 d)) =
      replayStat m d (linear P) := by
  funext r
  exact (linear_batch P hm (r.2 d)).symm

end
end Paper.RouteEstimates
