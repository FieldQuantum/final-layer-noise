import Paper.DepthProofReverse
import Mathlib.Algebra.BigOperators.Fin

/-!
# The unconditioned tilted sum over swap histories

Enumerating every sequence of intermediate label sets with its product of
kernel weights gives the exponential-moment inequality before any witness
or final-support restriction.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Finset Real Paper.DepthGeometry Paper.DepthNumbers
open scoped Classical
noncomputable section

variable {V R : Labels} {σ : ℕ → Fin 4} {L : Layers} {i n q : ℕ}

abbrev Route (V : Labels) (n : ℕ) := Fin n → ↥V.powerset

def previous (S : Labels) (ω : Route V n) (j : Fin n) : Labels :=
  Fin.cons (α := fun _ => Labels) S (fun j => (ω j).val) j.castSucc

def weight (L : Layers) (i : ℕ) (S : Labels) (ω : Route V n) : ℝ :=
  ∏ j : Fin n, kernel V (L (i+j.val)) (previous S ω j) (ω j).val

def bill (G : ℕ → Labels → ℝ) (i : ℕ) (S : Labels) (ω : Route V n) : ℝ :=
  ∑ j : Fin n, G (i+j.val) (previous S ω j)

def pathSum (V : Labels) (L : Layers) (G : ℕ → Labels → ℝ)
    (i n : ℕ) (S : Labels) : ℝ :=
  ∑ ω : Route V n, weight L i S ω * exp (bill G i S ω)

private theorem prev_head (S : Labels) (T : ↥V.powerset) (ω : Route V n) :
    previous S (Fin.cons T ω) 0 = S := by simp [previous]

private theorem prev_tail (S : Labels) (T : ↥V.powerset) (ω : Route V n) (j : Fin n) :
    previous S (Fin.cons T ω) j.succ = previous T.val ω j := by
  unfold previous
  rw [← Fin.succ_castSucc,Fin.cons_succ]
  generalize j.castSucc = k
  cases k using Fin.cases <;> simp

private theorem weight_cons (S : Labels) (T : ↥V.powerset) (ω : Route V n) :
    weight L i S (Fin.cons T ω) =
      kernel V (L i) S T.val * weight L (i+1) T.val ω := by
  unfold weight
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero,Nat.add_zero,prev_head,Fin.cons_zero,Fin.cons_succ,prev_tail]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [show i+j.succ.val = i+1+j.val by rw [Fin.val_succ]; omega]

private theorem bill_cons (G : ℕ → Labels → ℝ) (S : Labels) (T : ↥V.powerset)
    (ω : Route V n) :
    bill G i S (Fin.cons T ω) = G i S + bill G (i+1) T.val ω := by
  unfold bill
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.add_zero,prev_head,prev_tail]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show i+j.succ.val = i+1+j.val by rw [Fin.val_succ]; omega]


theorem pathSum_zero (V : Labels) (L : Layers) (G : ℕ → Labels → ℝ) (i : ℕ)
    (S : Labels) : pathSum V L G i 0 S = 1 := by
  simp [pathSum,weight,bill,Route]

theorem pathSum_succ (V : Labels) (L : Layers) (G : ℕ → Labels → ℝ) (i n : ℕ)
    (S : Labels) :
    pathSum V L G i (n+1) S =
      (∑ T ∈ V.powerset, kernel V (L i) S T * pathSum V L G (i+1) n T) * exp (G i S) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => ↥V.powerset)
  rw [← sum_coe_sort V.powerset (fun T => kernel V (L i) S T * pathSum V L G (i+1) n T),sum_mul]
  unfold pathSum
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  change weight L i S (Fin.cons T ω) * exp (bill G i S (Fin.cons T ω)) = _
  rw [weight_cons,bill_cons,exp_add]
  ring


theorem CoreSweep.pathSum_le (h : CoreSweep V R σ L q) (hσ : Cyclic σ) (hq : 7 < q)
    (ht : i+n=q) {P : ℕ → Labels} (hP : History V L i P) :
    pathSum V L (reverseCharge R q) i n (P i) ≤ exp (reversePotential σ R q i (P i)) := by
  induction n generalizing i P with
  | zero =>
    have hi : i = q := by omega
    simp [pathSum_zero,hi,reversePotential,show ¬q < 2 by omega,show q ≠ 2 by omega]
  | succ n ih =>
    have hi : i < q := by omega
    have hstep := h.step hσ hq hi hP
    rw [← kernel_test (h.internal i hi) (hP.inside i le_rfl)] at hstep
    rw [pathSum_succ]
    apply le_trans _ ((mul_le_mul_of_nonneg_right hstep
      (exp_pos (reverseCharge R q i (P i))).le).trans_eq
        (by rw [← exp_add,sub_add_cancel]))
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    refine sum_le_sum fun T hT => ?_
    rcases (kernel_nonneg (L i) (P i) hT).eq_or_lt with hz | hp
    · rw [← hz,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ hp.le
    simpa only [Function.update_self] using
      ih (i := i+1) (by omega) (hP.extend hT hp)

/-- The sum of the original path weights times the exponential of the
full intermediate disagreement count is bounded by the split mass. -/
theorem CoreSweep.exponential_moment (h : CoreSweep V R σ L q) (hσ : Cyclic σ) (hq : 7 < q)
    {a : Labels → ℝ} (ha : ∀ S ∈ V.powerset, 0 ≤ a S) :
    (∑ S ∈ V.powerset, ∑ ω : Route V q,
      a S * weight L 0 S ω *
        exp ((κ:ℝ) * ∑ j : Fin q, if 3 ≤ j.val ∧ j.val+1 < q then
          (disagreements R (Paper.DepthProof.previous S ω j):ℝ) else 0)) ≤
      ∑ S ∈ V.powerset, a S := by
  refine sum_le_sum fun S hS => ?_
  have hP : History V L 0 (fun _ => S) :=
    ⟨fun _ _ => hS,by intro i hi; omega⟩
  have he : pathSum V L (reverseCharge R q) 0 q S ≤ 1 := by
    simpa only [reversePotential,show (0:ℕ) < 2 by decide,if_true,exp_zero] using
      h.pathSum_le hσ hq (Nat.zero_add q) hP
  refine le_trans ?_ (mul_le_of_le_one_right (ha S hS) he)
  rw [pathSum,mul_sum]
  refine sum_le_sum fun ω _ => le_of_eq ?_
  rw [mul_assoc,bill,mul_sum]
  simp only [reverseCharge,periodCharge,Nat.zero_add,mul_ite,mul_zero]

end
end Paper.DepthProof
