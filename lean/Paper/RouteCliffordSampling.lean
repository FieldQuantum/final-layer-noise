import Paper.RouteCliffordNoise
import Paper.EmpiricalScores

/-!
# Figure 4b and SM S10. From independent circuit draws to the plotted mean

A trial draws a circuit, replacement flags at its gates, and a readout
mask. The expected sample mean of the half-counts bounds the average
physical TV. A finite sample by itself supplies no deterministic upper
bound on a population mean.
-/

set_option autoImplicit false

namespace Paper.RouteClifford

open Finset FinalLayer Paper.Circuit Paper.Empirical Paper.Empirical.Binary
open Paper.ObservableMean
noncomputable section

variable {I : Type} {L m : ℕ}

abbrev Trial (G : I → List (Operation (Site L))) :=
  Σ i : I, (Fin (G i).length → Bool) × Finset (Site L)

def trialWeight (G : I → List (Operation (Site L))) (μ : I → ℝ) (p q : ℝ)
    (x : Trial G) : ℝ :=
  μ x.1 * flagWeight p x.2.1 * maskWeight (2*q) x.2.2

def trialCount (G : I → List (Operation (Site L))) (C : Replay.Decoder)
    (w : ℕ) (x : Trial G) : ℕ :=
  Replay.count ((marked (G x.1) x.2.1).map (Replay.encode C)) (univ \ x.2.2) w

section Experiment

variable [Fintype I] (G : I → List (Operation (Site L))) {μ : I → ℝ}
    {p q : ℝ} {C : Replay.Decoder}

theorem trial_law (hμ : ∀ i, 0 ≤ μ i) (sμ : ∑ i, μ i = 1)
    (hp : p ∈ Set.Icc (0 : ℝ) (15/16)) (hq : q ∈ Set.Icc (0 : ℝ) (1/2)) :
    (∀ x, 0 ≤ trialWeight G μ p q x) ∧ (∑ x, trialWeight G μ p q x) = 1 := by
  constructor
  · intro x
    exact mul_nonneg (mul_nonneg (hμ _) (flag_nonneg hp _))
      (mul_nonneg (pow_nonneg (by linarith [hq.1]) _) (pow_nonneg (by linarith [hq.2]) _))
  · have hs : ∑ S : Finset (Site L), maskWeight (2*q) S = 1 := by
      rw [← powerset_univ]
      exact mask_normalized _
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type, trialWeight, ← mul_sum, hs, mul_one, flag_sum, sμ]

/-- These expectations use one mask and one flag history per draw. -/
theorem trial_means (μ : I → ℝ) (p q : ℝ) (w : ℕ) (hC : Replay.Correct C) :
    mean (trialWeight G μ p q) (violation ∘ trialCount G C w) =
        mean μ (retainedMean p q w ∘ G) ∧
      mean (trialWeight G μ p q) (fun x => (trialCount G C w x : ℝ) / 2) =
        mean μ (population p q w ∘ G) := by
  constructor <;> unfold mean <;> rw [Fintype.sum_sigma] <;>
    simp only [Fintype.sum_prod_type, trialWeight, trialCount, Function.comp_apply,
      replay_hits hC, population, observable, retainedMean, mul_sum, mul_assoc]

/-- The replay averages are compared in expectation over independent trials.
The circuit family may include several signed representatives of an action. -/
theorem batch (hμ : ∀ i, 0 ≤ μ i) (sμ : ∑ i, μ i = 1) (hC : Replay.Correct C)
    (hp : p ∈ Set.Icc (0 : ℝ) (15/16)) (hq : q ∈ Set.Icc (0 : ℝ) (1/2))
    (w : ℕ) (hm : 0 < m) :
    let k := trialCount G C w
    let draws : (Fin m → Trial G) → ℝ := iid (trialWeight G μ p q)
    let exactMean := mean draws (empirical (violation ∘ k))
    let plotted := mean draws (empirical (fun x => (k x : ℝ) / 2))
    mean μ (fun i => tv (target p q (G i)) (sampler p q w (G i))) ≤ exactMean ∧
      exactMean ≤ plotted ∧ plotted = mean μ (population p q w ∘ G) := by
  have hs := (trial_law G hμ sμ hp hq).2
  obtain ⟨he,hp'⟩ := trial_means G μ p q w hC
  dsimp only
  rw [empirical_mean hs _ hm, empirical_mean hs _ hm, he, hp']
  exact ⟨sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (physical (G i) w hp hq).1 (hμ i),
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (physical (G i) w hp hq).2 (hμ i), rfl⟩

end Experiment

/-- The exact integer total and sum of squares used by the replay, with
one observation per circuit for the error bar. -/
theorem integer_statistics (f : I → ℕ) (xs : Fin m → I) (hm : 1 < m) :
    let total := (∑ j, f (xs j) : ℕ)
    let squares := (∑ j, f (xs j)^2 : ℕ)
    let score := fun i => (f i : ℝ) / 2
    empirical score xs = (total : ℝ) / (2*m) ∧
      circuitSE score xs ^ 2 =
        ((m : ℝ)*squares - (total : ℝ)^2) / (4*(m : ℝ)^2*((m : ℝ)-1)) := by
  intro total squares score
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have he : empirical score xs = (total : ℝ) / (2*m) := by
    simp only [empirical, score, ← sum_div, div_div, total, Nat.cast_sum]
  have hs : (∑ j, score (xs j)^2) = (squares : ℝ)/4 := by
    simp only [score, div_pow, ← sum_div, squares, Nat.cast_sum, Nat.cast_pow]
    norm_num
  refine ⟨he, ?_⟩
  rw [circuitSE_sq _ _ hm, batch_center score xs 0 (by omega)]
  simp only [sub_zero, he, hs]
  have hn : (m : ℝ) - 1 ≠ 0 := (sub_pos.mpr hm').ne'
  field_simp
  ring

end
end Paper.RouteClifford
