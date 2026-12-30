import Paper.EmpiricalConditional
import Paper.EmpiricalScores
import Paper.EmpiricalFit

/-!
# SM S9. Linear XEB, mask stratification and the reported summaries

These formulas separate arithmetic on quoted inputs from the external
calibration and experimental records. No statistical independence is
needed for the per-instance arithmetic or the error-bar identity.
-/

set_option autoImplicit false
namespace Paper.Empirical.Calibration
open Finset FinalLayer Paper.Circuit Paper.ObservableMean Paper.Sampler Paper.Heterogeneous
open Paper.Empirical.Patch
noncomputable section

theorem patch_sizes :
    8 + 8 + 8 + 7 = 31 ∧ 21 + 22 + 21 + 19 = 83 ∧ 25 + 20 + 22 = 67 := by
  decide +kernel

theorem shot_counts :
    6 * 20 * 50000 = 6000000 ∧ (6+4) * 20 * 50000 = 10000000 ∧
    ((40-8)/4+1) * 20 * 100000 * 3 = 54000000 := by
  decide +kernel

/-- Percentages are kept in the units of the printed table. -/
theorem assignment_means :
    ((0.4458 : ℚ) + 1.0858)/2 = 0.7658 ∧
    ((0.5080 : ℚ) + 1.1966)/2 = 0.8523 ∧
    ((1.3000 : ℚ) + 1.3000)/2 = 1.3000 := by
  norm_num

theorem rates :
    (20 : ℕ) + 4 = 24 ∧
    (0.013 : ℚ) * 100 = 1.3 ∧ (0.013 + 0.013 : ℚ) * 100 = 2.6 ∧
    (1/10000 : ℚ) * 100 = 0.01 ∧ (2/10000 : ℚ) * 100 = 0.02 := by
  norm_num

theorem sycamore_readout :
    assignment 0.013 0.013 = localKernel 0.026 (1/2) := by
  unfold assignment
  norm_num

section Readout
variable {X : Type} [DecidableEq X] [Fintype X]

def score (n : ℕ) (p q : (X → Bool) → ℝ) : ℝ := 2^n * mean q p - 1

theorem exact_average (n : ℕ) (p q : (X → Bool) → ℝ) (s : ∑ x, q x = 1) :
    score n p q = ∑ x, q x * ((2 : ℝ)^n * p x - 1) := by
  simp only [score,mean,mul_sum,mul_sub,mul_one,sum_sub_distrib,s]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem score_mix {Ω : Type} [Fintype Ω] {u : Ω → ℝ} (s : ∑ a, u a = 1)
    (n : ℕ) (p : (X → Bool) → ℝ) (Q : Ω → (X → Bool) → ℝ) :
    score n p (push u Q) = mean u (fun a => score n p (Q a)) := by
  simp only [score,mean,push,sum_mul,mul_sum,mul_sub,mul_one,sum_sub_distrib,s]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem empty_mask (P : (X → Bool) → ℝ) (q : X → ℝ) :
    push (marginalDist P (univ \ ∅)) (fill q ∅) = P := by
  funext y
  rw [push,sum_eq_single (Sampler.restrict (univ \ ∅) y)]
  · rw [fill_value,if_pos rfl,prod_empty,mul_one]
    have h : univ.filter (agreeOn (univ \ ∅) (pad (univ \ ∅)
        (Sampler.restrict (univ \ ∅) y))) = {y} := by
      ext x
      simp [agreeOn,pad,Sampler.restrict,funext_iff]
    rw [marginalDist,marginalOn,h,sum_singleton]
  · exact fun z _ hz => mul_eq_zero_of_right _ ((fill_value _ _ _ _).trans (if_neg hz))
  · exact fun h => (h (mem_univ _)).elim

def maskedScore (n : ℕ) (p P : (X → Bool) → ℝ) (q : X → ℝ) (S : Finset X) : ℝ :=
  score n p (push (marginalDist P (univ \ S)) (fill q S))

theorem readout_strata {γ : X → ℝ} (hγ : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (p P : (X → Bool) → ℝ) (q : X → ℝ) :
    let a := ∏ i, (1-γ i)
    score n p (push P (productKernel γ q)) = a * score n p P +
      (1-a) * mean (Conditional.except (weight γ) ∅) (maskedScore n p P q) := by
  intro a
  have hw : weight γ ∅ = a := by simp [weight,a]
  rw [exact_mask,score_mix (weight_sum γ)]
  change mean (weight γ) (maskedScore n p P q) = _
  rw [Conditional.split (weight_nonneg hγ) (weight_sum γ) ∅,hw,
    show maskedScore n p P q ∅ = score n p P by rw [maskedScore,empty_mask]]

end Readout

section Instances
variable {R : Type} [Fintype R] [DecidableEq R] {V : R → Type}
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)] {M : ℕ}

abbrev Batch (V : R → Type) (M : ℕ) := ∀ r, Fin M → (V r → Bool)

def instanceScore (gs : List (Instruction V)) (xs : Batch V M) : ℝ :=
  ∏ r, xeb (Fintype.card (V r)) (bornProb (patchState gs r)) (xs r)

def twenty (v : Fin 20 → ℝ) : ℝ := (∑ i, v i) / 20

theorem twenty_product (gs : Fin 20 → List (Instruction V)) (xs : Fin 20 → Batch V M) :
    twenty (fun i => instanceScore (gs i) (xs i)) =
      (∑ i, ∏ r, ((2 : ℝ)^Fintype.card (V r) / M *
        (∑ j, ‖patchState (gs i) r (configBoolEquiv _ (xs i r j))‖^2) - 1)) / 20 := rfl

theorem twenty_se (v : Fin 20 → ℝ) :
    circuitSE id v ^ 2 = (∑ i, (v i - twenty v)^2) / 380 := by
  rw [circuitSE_sq id v (by decide)]
  norm_num [empirical,twenty]

theorem twenty_fit {D : Type} [Fintype D] [Nonempty D] (cycles : D → ℝ)
    (scores : D → Fin 20 → ℝ) {i j : D} (hd : cycles i ≠ cycles j)
    (hv : ∀ k, 0 < twenty (scores k)) (a b t : ℝ) :
    let v := fun k => twenty (scores k)
    (∑ k, Real.log (v k / Fit.exponential cycles v (cycles k))^2) ≤
      (∑ k, Real.log (v k / Real.exp (a + b * cycles k))^2) ∧
    1 - Fit.exponential cycles v (t + 1) / Fit.exponential cycles v t =
      1 - Real.exp (Fit.slope cycles (fun k => Real.log (v k))) :=
  Fit.log_fit cycles _ (Fit.spread_pos hd) hv a b t

end Instances
end
end Paper.Empirical.Calibration
