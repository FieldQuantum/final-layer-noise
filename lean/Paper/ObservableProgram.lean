import Paper.ObservableProgramDefs
import Paper.WalshProductEstimator

/-!
# Uniform seed fibers and the trace error of the finite-word estimator

The independent output law follows from exact counts over the source
words. The error compares the rational output with the complex trace on
the physical density operator.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Finset MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete

noncomputable section

variable {R X : Type*} {m : ℕ}

theorem estimate_real (run : R → X) (b : ℕ) (g : X → ℤ) (r : Fin m → R) :
    (estimate run b g r : ℝ) = ObservableMean.empirical (value b g) (run ∘ r) := by
  unfold estimate numerator denominator ObservableMean.empirical
  simp only [value,Function.comp_apply,← Finset.sum_div,div_div]
  push_cast
  ring

theorem numerator_bound {ε : ℝ} (hε : ε ≤ 1) {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {b : ℕ} {g : X → ℤ} (hg : ∀ x, |value b g x - f x| ≤ ε/2) (x : X) :
    (g x).natAbs ≤ 2^(b+1) := by
  have h : |value b g x| ≤ 2 := by
    have he := abs_sub_le (value b g x) (f x) 0
    rw [sub_zero,sub_zero] at he
    linarith [hg x,hf x]
  rw [value, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^b),
    div_le_iff₀ (by positivity : (0 : ℝ) < 2^b), mul_comm, ← pow_succ] at h
  have hz : |g x| ≤ ((2 ^ (b+1) : ℕ) : ℤ) := by exact_mod_cast h
  rw [← Int.natCast_natAbs] at hz
  exact_mod_cast hz

section Words
variable [Fintype R] [DecidableEq X]

/-- The probability of each output under the uniform finite seed. -/
def law (run : R → X) (x : X) : ℝ :=
  ((univ.filter fun r => run r = x).card : ℝ) / Fintype.card R

theorem law_nonneg (run : R → X) (x : X) : 0 ≤ law run x := by
  unfold law
  positivity

/-- A joint output fiber is the Cartesian product of the individual
seed fibers. This gives independence conditional on the given program. -/
theorem iid_law (run : R → X) (xs : Fin m → X) :
    ObservableMean.iid (law run) xs = law (fun r : Fin m → R => run ∘ r) xs := by
  unfold ObservableMean.iid law
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow]
  congr 1
  have h :
      (∏ i, ∑ r : R, if run r = xs i then (1 : ℝ) else 0) =
      ∑ r : Fin m → R, if run ∘ r = xs then (1 : ℝ) else 0 := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun r _ => ?_
    by_cases he : run ∘ r = xs
    · have hi (i : Fin m) : run (r i) = xs i := congrFun he i
      simp [hi,he]
    · rw [if_neg he]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simpa only [sum_boole] using h

variable [Fintype X]

theorem law_sum [Nonempty R] (run : R → X) : ∑ x, law run x = 1 := by
  unfold law
  rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  rw [filter_true_of_mem (fun _ _ => mem_univ _),card_univ]
  exact div_self (by positivity)
end Words

theorem average [Fintype R] [Fintype X] [DecidableEq X]
    (run : R → X) (F : X → ℝ) :
    (∑ r, F (run r)) / Fintype.card R = ∑ x, law run x * F x := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (univ : Finset R)) (t := (univ : Finset X)) (g := run)
    (fun _ _ => mem_univ _) (fun r => F (run r))
  rw [← hfib, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl (fun r hr => congrArg F (mem_filter.mp hr).2),sum_const,
    nsmul_eq_mul,law,div_mul_eq_mul_div]

theorem batch_average [Fintype R] [Fintype X] [DecidableEq X]
    (run : R → X) (F : (Fin m → X) → ℝ) :
    (∑ r : Fin m → R, F (run ∘ r)) / Fintype.card (Fin m → R) =
      ∑ xs, ObservableMean.iid (law run) xs * F xs := by
  simp_rw [iid_law]
  exact average (fun r => run ∘ r) F

variable {I : Type} [Fintype I] [DecidableEq I] [Fintype R]

def target (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (f : (I → Bool) → ℝ) : ℂ :=
  (BasisTrace.observable V f * BasisTrace.noisyState N (BasisTrace.pureDensity ψ)).trace

/-- Conditional mean of the absolute error over all independent input
words. The physical expectation has not been replaced by an expectation
under the approximate sampling law. -/
def mae (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (run : R → I → Bool) (f : (I → Bool) → ℝ)
    (b : ℕ) (g : (I → Bool) → ℤ) (m : ℕ) : ℝ :=
  (∑ r : Fin m → R, ‖(estimate run b g r : ℂ) - target N V ψ f‖) /
    Fintype.card (Fin m → R)

theorem mae_eq (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (run : R → I → Bool) (f : (I → Bool) → ℝ)
    (b : ℕ) (g : (I → Bool) → ℤ) (m : ℕ) :
    mae N V ψ run f b g m =
      ObservableMean.roundedMAE (BasisTrace.law N V ψ) (law run) f (value b g) m := by
  unfold mae target
  rw [← WalshProduct.traceMAE_eq]
  simp_rw [← Complex.ofReal_ratCast, estimate_real]
  exact batch_average run
    (fun xs => ‖(ObservableMean.empirical (value b g) xs : ℂ) - target N V ψ f‖)

variable [Nonempty R]

theorem mae_bound (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (run : R → I → Bool) (f : (I → Bool) → ℝ)
    (b : ℕ) (g : (I → Bool) → ℤ) (hf : ∀ x, |f x| ≤ 1) {δ : ℝ}
    (hg : ∀ x, |value b g x - f x| ≤ δ) (hm : 0 < m) :
    mae N V ψ run f b g m ≤
      2 * tv (BasisTrace.law N V ψ) (law run) + 1 / Real.sqrt m + δ := by
  rw [mae_eq]
  exact (ObservableMean.rounded_bound _ (law_nonneg run) (law_sum run) hg hm).trans
    (add_le_add (ObservableMean.mae_bound _ (law_nonneg run) (law_sum run) hf hm) le_rfl)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Any ensemble with the expected TV guarantee, including any choice of
matching order, admits the finite-word estimate for every m ≥ 4/ε². -/
theorem estimation (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (run : Ω → R → I → Bool) (f : (I → Bool) → ℝ)
    (b : ℕ) (g : (I → Bool) → ℤ)
    (hp : ∀ x, Measurable fun a => BasisTrace.law N V (ψ a) x)
    (hq : ∀ x, Measurable fun a => law (run a) x)
    (hf : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ x, |value b g x - f x| ≤ ε/2)
    (hi : Integrable (fun a => tv (BasisTrace.law N V (ψ a)) (law (run a))) μ)
    (ht : (∫ a, tv (BasisTrace.law N V (ψ a)) (law (run a)) ∂μ) ≤ ε)
    (hrep : 4 / ε^2 ≤ (m : ℝ)) :
    Integrable (fun a => mae N V (ψ a) (run a) f b g m) μ ∧
      (∫ a, mae N V (ψ a) (run a) f b g m ∂μ) ≤ 3 * ε := by
  have hc : 1 / (ε/2)^2 ≤ (m : ℝ) := by
    rw [show 1 / (ε/2)^2 = 4 / ε^2 by field_simp; ring]
    exact hrep
  obtain ⟨hm, hs⟩ := ObservableMean.sample_count (half_pos hε) hc
  have hd : Integrable (fun a => 2 * tv (BasisTrace.law N V (ψ a)) (law (run a)) + ε) μ :=
    (hi.const_mul 2).add (integrable_const (μ := μ) ε)
  have hb (a : Ω) : mae N V (ψ a) (run a) f b g m ≤
      2 * tv (BasisTrace.law N V (ψ a)) (law (run a)) + ε := by
    exact (mae_bound _ _ _ _ _ _ _ hf hg hm).trans (by linarith)
  have hJ : Integrable (fun a => mae N V (ψ a) (run a) f b g m) μ := by
    have hmeas : Measurable (fun a => mae N V (ψ a) (run a) f b g m) := by
      simp_rw [mae_eq]
      exact ObservableMean.measurable_roundedMAE hp hq f (value b g) m
    apply hd.mono' hmeas.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun a => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ mae N V (ψ a) (run a) f b g m by
      unfold mae; positivity)]
    exact hb a
  refine ⟨hJ,(integral_mono hJ hd hb).trans ?_⟩
  rw [integral_add (hi.const_mul 2) (integrable_const _),integral_const_mul,
    show (∫ _ : Ω, ε ∂μ) = ε by simp]
  linarith

end
end Paper.ObservableProgram
