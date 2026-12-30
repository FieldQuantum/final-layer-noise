import Paper.ObservableProgram

/-!
# Exact observable values and dyadic approximants in S7

The first estimates use exact real function values and need only
m ≥ 1/ε² repetitions. The final lemmas give the accuracy of a signed
dyadic floor at a prescribed precision. Efficient evaluation of such
values is a separate hypothesis on the supplied function.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Finset MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
noncomputable section

variable {R X : Type*} {m : ℕ}

def exactMean (run : R → X) (f : X → ℝ) (r : Fin m → R) : ℝ :=
  ObservableMean.empirical f (run ∘ r)

/-- The conditional variance identity is an equality over the seed
arrays. It holds even for many-to-one sample programs. -/
theorem exact_variance [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
    (run : R → X) (f : X → ℝ) (hm : 0 < m) :
    (∑ r : Fin m → R, (exactMean run f r - ObservableMean.mean (law run) f)^2) /
      Fintype.card (Fin m → R) =
    (∑ x, law run x * (f x - ObservableMean.mean (law run) f)^2) / m := by
  exact (batch_average run (fun xs : Fin m → X =>
    (ObservableMean.empirical f xs - ObservableMean.mean (law run) f)^2)).trans
    (ObservableMean.empirical_variance (law_sum run) f hm)

section Exact
variable {I : Type} [Fintype I] [DecidableEq I] [Fintype R]

def exactMAE (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (run : R → I → Bool) (f : (I → Bool) → ℝ) (m : ℕ) : ℝ :=
  (∑ r : Fin m → R, ‖(exactMean run f r : ℂ) - target N V ψ f‖) /
    Fintype.card (Fin m → R)

theorem exactMAE_eq (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (run : R → I → Bool) (f : (I → Bool) → ℝ) (m : ℕ) :
    exactMAE N V ψ run f m = ObservableMean.mae (BasisTrace.law N V ψ) (law run) f m := by
  exact (batch_average run
    (fun xs : Fin m → (I → Bool) => ‖(ObservableMean.empirical f xs : ℂ) - target N V ψ f‖)).trans
    (WalshProduct.traceMAE_eq N V ψ f (law run) f m)

theorem exact_estimation [Nonempty R] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (run : Ω → R → I → Bool) (f : (I → Bool) → ℝ)
    (hp : ∀ x, Measurable fun a => BasisTrace.law N V (ψ a) x)
    (hq : ∀ x, Measurable fun a => law (run a) x)
    (hf : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hi : Integrable (fun a => tv (BasisTrace.law N V (ψ a)) (law (run a))) μ)
    (ht : (∫ a, tv (BasisTrace.law N V (ψ a)) (law (run a)) ∂μ) ≤ ε)
    (hrep : 1 / ε^2 ≤ (m : ℝ)) :
    Integrable (fun a => exactMAE N V (ψ a) (run a) f m) μ ∧
      (∫ a, exactMAE N V (ψ a) (run a) f m ∂μ) ≤ 3 * ε := by
  obtain ⟨hm, hs⟩ := ObservableMean.sample_count hε hrep
  obtain ⟨hI, he⟩ := ObservableMean.integral_mae_bound hp hq
    (fun a => law_nonneg (run a)) (fun a => law_sum (run a)) hf hm hi
  simp_rw [exactMAE_eq]
  exact ⟨hI,he.trans (by linarith)⟩

end Exact

/-- Signed numerator, including negative observable values. -/
def floorWord (b : ℕ) (f : X → ℝ) (x : X) : ℤ := ⌊f x * (2 : ℝ)^b⌋

theorem floorWord_error (b : ℕ) (f : X → ℝ) (x : X) :
    |value b (floorWord b f) x - f x| < 1 / (2 : ℝ)^b := by
  have hp : 0 < (2:ℝ)^b := by positivity
  unfold value floorWord
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_div_iff_of_pos_right hp]
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le (f x * (2:ℝ)^b),
    Int.lt_floor_add_one (f x * (2:ℝ)^b)]

theorem floorWord_bound {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) (b : ℕ) (x : X) :
    (floorWord b f x).natAbs ≤ 2^b := by
  have hp : 0 ≤ (2:ℝ)^b := by positivity
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hf x)
  have h₃ := mul_le_mul_of_nonneg_right h₁ hp
  have h₄ := mul_le_mul_of_nonneg_right h₂ hp
  have h : |floorWord b f x| ≤ (2:ℤ)^b := by
    apply abs_le.mpr
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · have hu : (floorWord b f x : ℝ) ≤ (2:ℝ)^b :=
        (Int.floor_le (f x * (2:ℝ)^b)).trans (by linarith)
      exact_mod_cast hu
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem floor_estimation {I : Type} [Fintype I] [DecidableEq I]
    [Fintype R] [Nonempty R] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (run : Ω → R → I → Bool) (f : (I → Bool) → ℝ) (b : ℕ)
    (hp : ∀ x, Measurable fun a => BasisTrace.law N V (ψ a) x)
    (hq : ∀ x, Measurable fun a => law (run a) x)
    (hf : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hb : 1 / (2 : ℝ)^b ≤ ε / 2)
    (hi : Integrable (fun a => tv (BasisTrace.law N V (ψ a)) (law (run a))) μ)
    (ht : (∫ a, tv (BasisTrace.law N V (ψ a)) (law (run a)) ∂μ) ≤ ε)
    (hrep : 4 / ε^2 ≤ (m : ℝ)) :
    Integrable (fun a => mae N V (ψ a) (run a) f b (floorWord b f) m) μ ∧
      (∫ a, mae N V (ψ a) (run a) f b (floorWord b f) m ∂μ) ≤ 3 * ε :=
  estimation N V ψ run f b (floorWord b f) hp hq hf hε
    (fun x => (floorWord_error b f x).le.trans hb) hi ht hrep

end
end Paper.ObservableProgram
