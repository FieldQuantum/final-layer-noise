import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Grouped inverse probability draws for finite outcome lists

A single row-pair variate can be used first on the prefixes and then on
the suffixes, by subtracting the masses of the earlier groups. The same
lookup can start at either end if ties are treated consistently. These
are deterministic identities for arbitrary nonnegative weights.
-/

set_option autoImplicit false

namespace Paper.ReviewIterate.Sampling
noncomputable section

variable {X : Type} (w : X → ℝ)

def mass : List X → ℝ
  | [] => 0
  | x :: xs => w x + mass xs

def left : List X → ℝ → Option X
  | [], _ => none
  | x :: xs, u => if u ≤ w x then some x else left xs (u-w x)

def right : List X → ℝ → Option X
  | [], _ => none
  | x :: xs, u => if u < w x then some x else right xs (u-w x)

theorem mass_append (xs ys : List X) : mass w (xs ++ ys) = mass w xs + mass w ys := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih => simp [mass,ih,add_assoc]

theorem mass_reverse (xs : List X) : mass w xs.reverse = mass w xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [mass_append,ih,mass,add_comm]

variable {w} (hw : ∀ x, 0 ≤ w x)
include hw

theorem mass_nonneg (xs : List X) : 0 ≤ mass w xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih => exact add_nonneg (hw a) ih

theorem left_skip (xs ys : List X) {u : ℝ} (h : mass w xs < u) :
    left w (xs ++ ys) u = left w ys (u - mass w xs) := by
  induction xs generalizing u with
  | nil => simp [mass]
  | cons a xs ih =>
    rw [mass] at h
    have ha := mass_nonneg hw xs
    rw [List.cons_append,left,if_neg (show ¬u ≤ w a by linarith), ih (by linarith), mass,
      sub_add_eq_sub_sub]

omit hw in
theorem left_first (xs ys : List X) {u : ℝ} (hu : 0 < u) (h : u ≤ mass w xs) :
    left w (xs ++ ys) u = left w xs u := by
  induction xs generalizing u with
  | nil => exact ((not_le_of_gt hu) h).elim
  | cons a xs ih =>
    rw [mass] at h
    rw [List.cons_append,left,left]
    split
    · rfl
    · exact ih (by linarith) (by linarith)

theorem right_skip (xs ys : List X) {u : ℝ} (h : mass w xs ≤ u) :
    right w (xs ++ ys) u = right w ys (u - mass w xs) := by
  induction xs generalizing u with
  | nil => simp [mass]
  | cons a xs ih =>
    rw [mass] at h
    have ha := mass_nonneg hw xs
    rw [List.cons_append,right,if_neg (show ¬u < w a by linarith), ih (by linarith), mass,
      sub_add_eq_sub_sub]

omit hw in
theorem right_first (xs ys : List X) {u : ℝ} (hu : 0 ≤ u) (h : u < mass w xs) :
    right w (xs ++ ys) u = right w xs u := by
  induction xs generalizing u with
  | nil => exact ((not_lt_of_ge hu) h).elim
  | cons a xs ih =>
    rw [mass] at h
    rw [List.cons_append,right,right]
    split
    · rfl
    · exact ih (by linarith) (by linarith)

/-- The reverse scan skips a tie exactly when the forward scan would
select the last entry before it. The formula allows zero weights. -/
theorem reflected (xs : List X) {u : ℝ} (hu : 0 < u) (h : u ≤ mass w xs) :
    right w xs.reverse (mass w xs-u) = left w xs u := by
  induction xs generalizing u with
  | nil => exact ((not_le_of_gt hu) h).elim
  | cons a xs ih =>
    rw [mass] at h
    rw [List.reverse_cons,left,mass]
    split
    · rw [right_skip hw _ _ (by rw [mass_reverse]; linarith),mass_reverse,right,
        if_pos (by linarith)]
    · rw [right_first _ _ (by linarith) (by rw [mass_reverse]; linarith)]
      rw [show w a + mass w xs - u = mass w xs - (u-w a) by linarith]
      exact ih (by linarith) (by linarith)

def grouped (w : X → ℝ) : List (List X) → ℝ → Option X
  | [], _ => none
  | xs :: rest, u =>
    if u ≤ mass w xs then
      if u ≤ mass w xs / 2 then left w xs u else right w xs.reverse (mass w xs-u)
    else grouped w rest (u-mass w xs)

/-- Prefix grouping and a choice of scan direction preserve every
inverse draw at positive input, including at a cumulative breakpoint. -/
theorem grouped_eq (groups : List (List X)) {u : ℝ} (hu : 0 < u) :
    grouped w groups u = left w groups.flatten u := by
  induction groups generalizing u with
  | nil => rfl
  | cons xs rest ih =>
    rw [List.flatten_cons,grouped]
    split
    · rw [left_first _ _ hu ‹_›]
      split
      · rfl
      · exact reflected hw _ hu ‹_›
    · rw [left_skip hw _ _ (not_le.mp ‹_›)]
      exact ih (by linarith)

end
end Paper.ReviewIterate.Sampling
