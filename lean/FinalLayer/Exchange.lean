import FinalLayer.Finite
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto

/-! Determinant expansion and component exchange. Absorb the exterior
Walsh character into the real coefficient m S at fixed exterior record.
Factorization is only needed across the selected component cut. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

variable {I : Type*} [DecidableEq I]

abbrev SupportPair (I : Type*) := Finset I × Finset I

def occupied (p : SupportPair I) : Finset I := p.1 ∪ p.2

def swapIn (C A B : Finset I) := (A \ C) ∪ (B ∩ C)

def exchange (C : Finset I → Finset I) (p : SupportPair I) : SupportPair I :=
  let V := C (occupied p)
  (swapIn V p.1 p.2, swapIn V p.2 p.1)

theorem swap_mem (A B V : Finset I) (x : I) :
    x ∈ swapIn V A B ↔ (x ∈ A ∧ x ∉ V) ∨ (x ∈ B ∧ x ∈ V) := by
  simp [swapIn]

theorem exchange_union (C : Finset I → Finset I) (p : SupportPair I) :
    occupied (exchange C p) = occupied p := by
  ext x
  simp only [occupied,exchange,mem_union,swap_mem]
  tauto

theorem exchange_twice (C : Finset I → Finset I) (p : SupportPair I) :
    exchange C (exchange C p) = p := by
  conv_lhs => unfold exchange
  change (swapIn (C (occupied (exchange C p))) (exchange C p).1 (exchange C p).2,
    swapIn (C (occupied (exchange C p))) (exchange C p).2 (exchange C p).1) = _
  rw [exchange_union]
  apply Prod.ext <;> ext x <;> simp only [exchange,swap_mem] <;> tauto

def exchangeEquiv (C : Finset I → Finset I) : SupportPair I ≃ SupportPair I :=
  ⟨exchange C,exchange C,exchange_twice C,exchange_twice C⟩

def walshSign (i : I) (S : Finset I) : ℝ := if i ∈ S then -1 else 1

def kernel (m : Finset I → ℝ) (i j : I) (p : SupportPair I) :=
  m p.1 * m p.2 * walshSign i p.2 * (walshSign j p.2 - walshSign j p.1)

def Splits (m : Finset I → ℝ) (V S : Finset I) : Prop :=
  m S = m (S \ V) * m (S ∩ V)

theorem split_swap (m : Finset I → ℝ) (V A B : Finset I)
    (ha : Splits m V A) (hb : Splits m V B)
    (hc : Splits m V (swapIn V A B)) (hd : Splits m V (swapIn V B A)) :
    m (swapIn V A B) * m (swapIn V B A) = m A * m B := by
  have he (X Y : Finset I) : swapIn V X Y \ V = X \ V := by
    ext x; simp only [mem_sdiff,swap_mem]; tauto
  have hf (X Y : Finset I) : swapIn V X Y ∩ V = Y ∩ V := by
    ext x; simp only [mem_inter,swap_mem]; tauto
  unfold Splits at *
  rw [hc,hd,he,he,hf,hf,ha,hb]
  ring

theorem kernel_exchange {m : Finset I → ℝ} {i j : I} {C : Finset I → Finset I}
    (p : SupportPair I) (hi : i ∉ C (occupied p))
    (hj : j ∈ occupied p → j ∈ C (occupied p))
    (hs : ∀ S ⊆ occupied p, Splits m (C (occupied p)) S) :
    kernel m i j (exchange C p) = -kernel m i j p := by
  have hsub : ∀ q : SupportPair I, q.1 ⊆ occupied q ∧ q.2 ⊆ occupied q :=
    fun _ => ⟨subset_union_left, subset_union_right⟩
  have hq := hsub (exchange C p)
  rw [exchange_union] at hq
  have he := split_swap m _ _ _ (hs _ (hsub p).1) (hs _ (hsub p).2) (hs _ hq.1) (hs _ hq.2)
  have hfi : walshSign i (exchange C p).2 = walshSign i p.2 := by
    simp [walshSign, exchange, swap_mem, hi]
  have hfj : walshSign j (exchange C p).2 = walshSign j p.1 ∧
      walshSign j (exchange C p).1 = walshSign j p.2 := by
    by_cases h : j ∈ occupied p
    · simp [walshSign, exchange, swap_mem, hj h]
    · simp only [occupied, mem_union, not_or] at h
      simp [walshSign, exchange, swap_mem, h.1, h.2]
  unfold kernel
  rw [hfi,hfj.1,hfj.2]
  change m (exchange C p).1 * m (exchange C p).2 = _ at he
  rw [he]
  ring

variable [Fintype I]

def signedSum (m : Finset I → ℝ) (i j : I) (g : Finset I → ℝ) :=
  ∑ p : SupportPair I, g (occupied p) * kernel m i j p

/-- For disconnected supports the chosen cut must separate the endpoints
and yield disjoint-cone factorization. The case g = 1 requires no cut. -/
theorem component_exchange (m : Finset I → ℝ) (i j : I) (g : Finset I → ℝ)
    (C : Finset I → Finset I) (h : ∀ V, g V ≠ 1 →
      i ∉ C V ∧ (j ∈ V → j ∈ C V) ∧ ∀ S ⊆ V, Splits m (C V) S) :
    signedSum m i j g = signedSum m i j (fun _ => 1) := by
  let e := fun p => g (occupied p) * kernel m i j p - 1 * kernel m i j p
  have he : ∀ p, e (exchange C p) = - e p := by
    intro p
    dsimp only [e]
    rw [exchange_union]
    by_cases hp : g (occupied p) = 1
    · simp [hp]
    · obtain ⟨hi,hj,hs⟩ := h _ hp
      rw [kernel_exchange p hi hj hs]
      ring
  have hc : (∑ p, e (exchange C p)) = ∑ p, e p := Equiv.sum_comp (exchangeEquiv C) e
  simp_rw [he, sum_neg_distrib] at hc
  unfold signedSum
  rw [← sub_eq_zero, ← sum_sub_distrib]
  change (∑ p, e p) = 0
  linarith

/-- S6 is precisely the 2 by 2 determinant of the four endpoint
evaluations. No positivity of the Walsh coefficients is needed. -/
theorem walsh_determinant (m : Finset I → ℝ) (i j : I) :
    signedSum m i j (fun _ => 1) =
      det4 (∑ S, m S) (∑ S, m S * walshSign j S) (∑ S, m S * walshSign i S)
        (∑ S, m S * walshSign i S * walshSign j S) := by
  unfold signedSum det4
  rw [Fintype.sum_prod_type,sum_mul,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  simp only [kernel]
  ring

end
end FinalLayer
