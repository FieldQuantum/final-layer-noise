import Paper.RouteEstimatesPrefix
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SM S9. Repeating the full-circuit draw until it contains a fault

An attempt produces independent location flags. We reject the all-clear
flag vector before choosing the fault labels. We first sum the possible
numbers of failed attempts and then attach the labels conditional on
the accepted flags.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rejection

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Conditional
noncomputable section

variable {X : Type} [DecidableEq X] [Fintype X] {q : X → ℝ} {z : X}

def attempt (q : X → ℝ) (z x : X) (n : ℕ) :=
  (∏ _ : Fin n, q z) * (if x = z then 0 else q x)

omit [Fintype X] in
theorem accepted (hq : 0 ≤ q z) (hz : q z < 1) (x : X) :
    HasSum (attempt q z x) (except q z x) := by
  have h := (hasSum_geometric_of_lt_one hq hz).mul_right (if x = z then 0 else q x)
  unfold attempt
  simpa only [prod_const,card_univ,Fintype.card_fin,except,inv_mul_eq_div,
    ite_div,zero_div] using h

theorem terminates (hq : 0 ≤ q z) (sq : ∑ x, q x = 1) (hz : q z < 1) :
    (∑ x, ∑' n, attempt q z x n) = 1 := by
  simp_rw [fun x => (accepted hq hz x).tsum_eq]
  exact except_sum sq hz

def flag (q : X → ℝ) (z : X) (b : Bool) : ℝ := if b then 1-q z else q z

/-- The impossible event of a hit at a zero-rate location is assigned
a point mass so the kernel is normalized at every input. -/
def mark (q : X → ℝ) (z : X) (b : Bool) (x : X) : ℝ :=
  if b = true ∧ q z < 1 then except q z x else if x = z then 1 else 0

omit [Fintype X] [DecidableEq X] in
theorem flag_sum (q : X → ℝ) (z : X) : ∑ b, flag q z b = 1 := by simp [flag]

theorem mark_sum (sq : ∑ x, q x = 1) (z : X) (b : Bool) : ∑ x, mark q z b x = 1 := by
  by_cases h : b = true ∧ q z < 1
  · simpa only [mark,if_pos h] using except_sum sq h.2
  · simp [mark,h]

omit [Fintype X] in
theorem mark_nonneg (hq : ∀ x, 0 ≤ q x) (z : X) (b : Bool) (x : X) :
    0 ≤ mark q z b x := by
  unfold mark
  split
  · rename_i h
    exact except_nonneg hq h.2.le x
  · split <;> norm_num

theorem mark_mass (hq : ∀ x, 0 ≤ q x) (sq : ∑ x, q x = 1)
    (z : X) (b : Bool) (x : X) :
    flag q z b * mark q z b x = if b = decide (x ≠ z) then q x else 0 := by
  have hle := (single_le_sum (f := q) (fun i _ => hq i) (mem_univ z)).trans_eq sq
  have h := Conditional.split hq sq z (fun y => if y = x then 1 else 0)
  simp only [mean,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at h
  cases b
  · by_cases he : x = z <;> simp [mark,flag,he]
  · by_cases he : x = z
    · subst x
      rcases hle.eq_or_lt with hh | hh
      · simp [flag,hh]
      · simp [flag,mark,hh,except]
    · rw [if_neg (Ne.symm he),zero_add] at h
      rcases hle.eq_or_lt with hh | hh
      · simp [hh] at h
        simp [flag,hh,h]
      · simpa [flag,mark,hh,he] using h.symm

end
end Paper.RouteEstimates.Rejection
