import Paper.CyclePrecisionServices
import Paper.ObservableProgramScheduled

/-!
# A self-delimiting service for the S7 observable estimator

The bound on service time is a parameter of the proof. The program
asks for a dyadic at one guard digit and uses the returned field length
for adaptation. Its output represents a rational with positive denominator.
-/
set_option autoImplicit false
namespace Paper.ArticleEvaluator

open Finset MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.ObservableCost
open Paper.CyclePrecision (Reply)
open Paper.ObservableProgram (target costedMAE decoded law)

abbrev Evaluation (X : Type*) := ℕ → X → Reply

def Model {X : Type*} (g : Evaluation X) (n T j : ℕ) (f : X → ℝ) : Prop :=
  ∀ p x, (g p x).Certified p (T*(n+p+1)^j) (f x)

variable {X R : Type*} {n M A T j : ℕ} {ε : ℝ}
variable {g : Evaluation X} {f : X → ℝ}

def read (g : Evaluation X) (b : ℕ) (x : X) : ℤ × ℕ := (g (b+1) x).read b

def transcript (g : Evaluation X) (p : ℕ) (x : X) := ((g p x).data,(g p x).charge)

theorem Model.fits (h : Model g n T j f) (M : ℕ) :
    ResponseFits f (transcript g) (allowance T j n M) (precision n M) :=
  ⟨fun x => (h _ x).valid,fun x => (h _ x).lengths,fun x => (h _ x).time⟩

theorem Model.value_eq (h : Model g n T j f) (M : ℕ) :
    (fun x => (read g (precision n M) x).1) =
      fun x => (response (allowance T j n M) (precision n M) (transcript g) x).1 :=
  funext fun x => ((h (precision n M+1) x).read_spec (precision n M)).1

theorem Model.cost (h : Model g n T j f) (M : ℕ) (x : X) :
    (read g (precision n M) x).2 ≤ responseBudget (allowance T j n M) (precision n M) :=
  ((h (precision n M+1) x).read_spec (precision n M)).2

theorem Model.accurate (h : Model g n T j f) (hn : 1 ≤ n)
    (he : 0 < ε) (hM : 1/ε ≤ (M:ℝ)) (x : X) :
    |ObservableProgram.value (precision n M) (fun y => (read g (precision n M) y).1) x -
      f x| ≤ ε/2 := by
  rw [h.value_eq M]
  exact (h.fits M).accurate hn he hM x

theorem Model.magnitude (h : Model g n T j f) (hf : ∀ x, |f x| ≤ 1) (M : ℕ) (x : X) :
    (read g (precision n M) x).1.natAbs ≤ 2^(precision n M+1) := by
  rw [congrFun (h.value_eq M) x]
  exact (h.fits M).magnitude hf x

def execute (n M : ℕ) (run : R → X × ℕ) (g : Evaluation X)
    (r : Fin (repetitions M) → R) : (ℤ × ℕ) × ℕ :=
  let p := header n M
  let z := estimate run p.1.1 (read g p.1.1)
    (fun i : Fin p.1.2 => r (Fin.cast (congrArg Prod.snd (header_spec n M).1) i))
  (z.1,p.2+z.2)

private theorem transport {α : Type*} (p q : ℕ × ℕ) (h : p = q)
    (F : ℕ → {j : ℕ} → (Fin j → R) → α) (r : Fin q.2 → R) :
    F p.1 (fun i : Fin p.2 => r (Fin.cast (congrArg Prod.snd h) i)) = F q.1 r := by
  subst q
  rfl

theorem execute_eq (n M : ℕ) (run : R → X × ℕ)
    (g : Evaluation X) (r : Fin (repetitions M) → R) :
    let z := estimate run (precision n M) (read g (precision n M)) r
    execute n M run g r = (z.1,(header n M).2 + z.2) := by
  have ht := transport _ _ (header_spec n M).1
    (fun b {_} s => estimate run b (read g b) s) r
  simp only [execute]
  rw [ht]

def Word (n M C : ℕ) (y : (ℤ × ℕ) × ℕ) : Prop :=
  let W := digits (precision n M) (repetitions M)
  0 < y.1.2 ∧ y.1.2 = 2^precision n M * repetitions M ∧
    y.1.1.natAbs < 2^W ∧ y.1.2 < 2^W ∧ y.2 ≤ C

theorem Word.mono {C D : ℕ} {y : (ℤ × ℕ) × ℕ}
    (hy : Word n M C y) (h : C ≤ D) : Word n M D y :=
  ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1,hy.2.2.2.2.trans h⟩

theorem Model.output {run : R → X × ℕ} (h : Model g n T j f)
    (hf : ∀ x, |f x| ≤ 1) (hr : ∀ r, (run r).2 ≤ A)
    (hm : 0 < repetitions M) (r : Fin (repetitions M) → R) :
    Word n M (totalBudget A (allowance T j n M) n M) (execute n M run g r) := by
  have hg := h.cost M
  have hv := h.magnitude hf M
  obtain ⟨_,hp,ha,hb,hc⟩ := ObservableProgram.output_spec hr hg hv hm r
  rw [execute_eq]
  exact ⟨hp,congrArg Prod.snd (estimate_spec hr hg hv r).1,ha,hb,
    Nat.add_le_add (header_spec n M).2 hc⟩

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {R : Type*} [Fintype R]

/-- Conditional absolute error of the output tape. -/
def error (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (run : R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ)
    (g : Evaluation (I → Bool)) (n M : ℕ) : ℝ :=
  (∑ r : Fin (repetitions M) → R,
    let y := (execute n M run g r).1
    ‖(((y.1 : ℚ) / y.2 : ℚ) : ℂ) - target N V ψ f‖) /
    Fintype.card (Fin (repetitions M) → R)

theorem error_eq (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : State I) (run : R → (I → Bool) × ℕ) (f : (I → Bool) → ℝ)
    (g : Evaluation (I → Bool)) (n M : ℕ) :
    error N V ψ run f g n M =
      costedMAE N V ψ run f (precision n M) (read g (precision n M))
        (repetitions M) := by
  simp only [error, costedMAE, decoded, execute_eq]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {N : I → QubitChannel} {V : I → Gate Qubit}
  {ψ : Ω → State I} {run : Ω → R → (I → Bool) × ℕ}
  {u : (I → Bool) → ℝ} {v : Evaluation (I → Bool)}

def Guarantee (μ : Measure Ω) (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (run : Ω → R → (I → Bool) × ℕ)
    (u : (I → Bool) → ℝ) (v : Evaluation (I → Bool)) (n M C : ℕ) (δ : ℝ) : Prop :=
  let E := fun a => error N V (ψ a) (run a) u v n M
  (∀ a r, Word n M C (execute n M (run a) v r)) ∧
    Integrable E μ ∧ (∫ a, E a ∂μ) ≤ δ

theorem Guarantee.mono {C D : ℕ} {δ : ℝ}
    (h : Guarantee μ N V ψ run u v n M C ε) (hc : C ≤ D) (he : ε ≤ δ) :
    Guarantee μ N V ψ run u v n M D δ :=
  ⟨fun a r => (h.1 a r).mono hc,h.2.1,h.2.2.trans he⟩

theorem estimation [Nonempty R] [IsProbabilityMeasure μ] (N : I → QubitChannel) (V : I → Gate Qubit)
    (ψ : Ω → State I) (run : Ω → R → (I → Bool) × ℕ)
    (u : (I → Bool) → ℝ) (v : Evaluation (I → Bool))
    (hp : ∀ x, Measurable fun a => BasisTrace.law N V (ψ a) x)
    (hq : ∀ x, Measurable fun a => law (fun r => (run a r).1) x)
    (hf : ∀ x, |u x| ≤ 1) (he : 0 < ε) (hn : 1 ≤ n) (hM : 1/ε ≤ (M : ℝ))
    (hg : Model v n T j u)
    (hi : Integrable (fun a => tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1))) μ)
    (ht : (∫ a, tv (BasisTrace.law N V (ψ a)) (law (fun r => (run a r).1)) ∂μ) ≤ ε)
    (hrun : ∀ a r, (run a r).2 ≤ A) :
    Guarantee μ N V ψ run u v n M (totalBudget A (allowance T j n M) n M) (3*ε) := by
  refine ⟨fun a r => hg.output hf (hrun a) (repetitions_pos he hM) r, ?_⟩
  simp_rw [error_eq]
  exact (ObservableProgram.costed_estimation_of_bound N V ψ run u (precision n M)
    (read v (precision n M)) hp hq hf he (hg.magnitude hf M) (hg.accurate hn he hM)
    hi ht (repetitions_le he hM) hrun (hg.cost M)).2

end
end Paper.ArticleEvaluator
