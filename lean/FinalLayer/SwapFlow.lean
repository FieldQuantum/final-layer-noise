import FinalLayer.SwapSeed

/-! Time evolution in both bases. A representation of the terminal
swap law by separate rectangles is the only factorization input. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


variable {V : Type} [DecidableEq V] [Fintype V]

def labelWeight (e : V × V) (S T : Finset V) :=
  moveSwap e (fun R => if R = T then 1 else 0) S

def optLabelWeight (o : Option (V × V)) (S T : Finset V) : ℝ :=
  match o with
  | none => if S = T then 1 else 0
  | some e => labelWeight e S T

def optMoveSwap (o : Option (V × V)) (f : Finset V → ℝ) (S : Finset V) : ℝ :=
  match o with
  | none => f S
  | some e => moveSwap e f S

def swapFlow (U : Finset V) (e : ℕ → Option (V × V)) : ℕ → Finset V → ℝ
  | 0 => seed U
  | t+1 => fun T => ∑ S, swapFlow U e t S * optLabelWeight (e t) S T

theorem label_test (e : V × V) (S : Finset V) (f : Finset V → ℝ) :
    ∑ T, labelWeight e S T * f T = moveSwap e f S := by
  by_cases hs : e.1 ∈ S ↔ e.2 ∈ S
  · simp [labelWeight,moveSwap,hs,ite_mul]
  simp only [labelWeight,moveSwap,if_neg hs,mul_assoc,add_mul,← Finset.mul_sum,
    Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
  simp

theorem flow_test (U : Finset V) (e : ℕ → Option (V × V)) (t : ℕ) (f : Finset V → ℝ) :
    ∑ T, swapFlow U e (t+1) T * f T =
    ∑ S, swapFlow U e t S * optMoveSwap (e t) f S := by
  simp only [swapFlow,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← Finset.mul_sum]
  cases he : e t with
  | none => simp [optLabelWeight,optMoveSwap]
  | some a => simp [optLabelWeight,optMoveSwap,label_test]

theorem flow_basis (U : Finset V) (E : ℕ → Matching V) (e : ℕ → Option (V × V))
    (t : ℕ) (edges : ∀ i < t, ∃ p, e i = some p ∧ p.1 ≠ p.2 ∧ E i = {p}) (q : Word V) :
    evolve E (relaxed U) t q = ∑ S, swapFlow U e t S * swapCoeff S q := by
  induction t generalizing q with
  | zero => exact relaxed_expansion U q
  | succ t ih =>
    obtain ⟨p,hp,hn,he⟩ := edges t (by omega)
    rw [evolve,he,flow_test U e t (fun S => swapCoeff S q)]
    simp_rw [ih (fun i hi => edges i (by omega)),Finset.sum_mul,mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    rw [← Finset.mul_sum,hp,optMoveSwap,intertwine S p hn]

variable {r : ℕ} {H : Fin r → Type} [∀ i, Fintype (H i)]

/-- This equality is solely in the swap basis. The functions sites
assemble a joint label set from local choices. -/
def FactoredFlow (U : Finset V) (e : ℕ → Option (V × V)) (t : ℕ)
    (w : ∀ i, H i → ℝ) (sites : (∀ i, H i) → Finset V) :=
  ∀ f : Finset V → ℝ, ∑ S, swapFlow U e t S * f S =
    ∑ h : (∀ i, H i), (∏ i, w i (h i)) * f (sites h)

theorem expansion_from_flow (U : Finset V) (E : ℕ → Matching V) (e : ℕ → Option (V × V))
    (t : ℕ) (edges : ∀ i < t, ∃ p, e i = some p ∧ p.1 ≠ p.2 ∧ E i = {p})
    (w : ∀ i, H i → ℝ) (sites : (∀ i, H i) → Finset V)
    (hf : FactoredFlow U e t w sites) (q : Word V) :
    evolve E (relaxed U) t q =
      ∑ h : (∀ i, H i), (∏ i, w i (h i)) * swapCoeff (sites h) q := by
  rw [flow_basis U E e t edges q]
  exact hf (fun S => swapCoeff S q)

end
end FinalLayer
