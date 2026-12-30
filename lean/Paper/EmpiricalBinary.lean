import Paper.EmpiricalWindow
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# SM S10. Affine support from the measured Pauli moments

A state whose Z-string expectations are all zero or ±1 has a uniform
computational-basis law on an affine binary subspace. This file constructs
its space of translations explicitly. All arguments concern exact finite
laws, including those with many forbidden outcomes.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary

open Finset FinalLayer
noncomputable section

abbrev F := ZMod 2

variable {V : Type} [DecidableEq V] [Fintype V] {p : (V → Bool) → ℝ}

def DiscreteSpectrum (p : (V → Bool) → ℝ) : Prop :=
  ∀ A, walsh p A ≠ 0 → walsh p A ^ 2 = 1

theorem binary (a : F) : a = 0 ∨ a = 1 :=
  (show ∀ k : ZMod 2, k = 0 ∨ k = 1 by decide +kernel) a

def directionSign (s : V → F) (A : Finset V) : ℝ :=
  ∏ i ∈ A, if s i = 0 then (1 : ℝ) else -1

omit [DecidableEq V] [Fintype V] in
theorem direction_add (s t : V → F) (A : Finset V) :
    directionSign (s + t) A = directionSign s A * directionSign t A := by
  unfold directionSign
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply]
  rcases binary (s i) with h | h <;> rcases binary (t i) with g | g <;>
    norm_num [h, g, show (1 : F) + 1 = 0 by decide +kernel]

/-- The binary directions on which all measured deterministic parities
vanish. This is the homogeneous part of the affine support. -/
def directions (p : (V → Bool) → ℝ) : Submodule F (V → F) where
  carrier := {s | ∀ A, walsh p A ≠ 0 → directionSign s A = 1}
  zero_mem' := by intro A _; simp [directionSign]
  add_mem' := by
    intro a b ha hb A h
    rw [direction_add, ha A h, hb A h, one_mul]
  smul_mem' := by
    intro c a ha A h
    rcases binary c with h₀ | h₁
    · simp [h₀, directionSign]
    · rw [h₁, one_smul]
      exact ha A h

def toggle (s : V → F) (x : V → Bool) : V → Bool :=
  fun i => if s i = 0 then x i else !x i

omit [DecidableEq V] [Fintype V] in
theorem toggle_twice (s : V → F) (x : V → Bool) : toggle s (toggle s x) = x := by
  funext i
  unfold toggle
  split <;> simp

omit [DecidableEq V] [Fintype V] in
theorem toggle_character (s : V → F) (x : V → Bool) (A : Finset V) :
    character (toggle s x) A = character x A * directionSign s A := by
  unfold character directionSign
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases hx : x i <;> by_cases hs : s i = 0 <;> simp [signBit, toggle, hx, hs]

/-- Translation invariance follows from Walsh inversion. -/
theorem toggle_invariant {s : V → F} (hs : s ∈ directions p) (x : V → Bool) :
    p (toggle s x) = p x := by
  apply mul_left_cancel₀ (show (2 : ℝ)^Fintype.card V ≠ 0 by positivity)
  rw [← walsh_invert, ← walsh_invert]
  refine sum_congr rfl fun A _ => ?_
  rw [signedWalsh, signedWalsh, toggle_character]
  by_cases h : walsh p A = 0
  · rw [h, zero_mul, zero_mul]
  · rw [hs A h, mul_one]

def difference (x y : V → Bool) : V → F := fun i => if x i = y i then 0 else 1

omit [DecidableEq V] [Fintype V] in
theorem difference_sign (x y : V → Bool) (A : Finset V) :
    directionSign (difference x y) A = character x A * character y A := by
  unfold directionSign character
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases hx : x i <;> cases hy : y i <;> simp [difference, hx, hy, signBit]

omit [DecidableEq V] [Fintype V] in
theorem toggle_difference (x y : V → Bool) : toggle (difference x y) x = y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [toggle, difference, hx, hy]

omit [DecidableEq V] [Fintype V] in
theorem character_sq (x : V → Bool) (A : Finset V) : character x A ^ 2 = 1 := by
  rw [character, ← prod_pow]
  exact prod_eq_one fun i _ => by cases x i <;> norm_num [signBit]

/-- An extremal parity expectation fixes the parity on every positive
probability outcome. -/
theorem parity_fixed (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    {x : V → Bool} (hx : 0 < p x) {A : Finset V} (hA : walsh p A ^ 2 = 1) :
    character x A = walsh p A := by
  have he (y) : p y * (character y A - walsh p A)^2 =
      p y + p y * (walsh p A)^2 - p y * character y A * (2 * walsh p A) := by
    rw [sub_sq, character_sq]
    ring
  have hzero : (∑ y, p y * (character y A - walsh p A)^2) = 0 := by
    simp only [he, sum_sub_distrib, sum_add_distrib, ← sum_mul, sp]
    change 1 + 1 * walsh p A ^ 2 - walsh p A * (2 * walsh p A) = 0
    linarith
  have hh := (sum_eq_zero_iff_of_nonneg (fun y _ =>
    mul_nonneg (hp y) (sq_nonneg (character y A - walsh p A)))).mp hzero x (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hx.ne'))

theorem difference_mem (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (hd : DiscreteSpectrum p) {x y : V → Bool} (hx : 0 < p x) (hy : 0 < p y) :
    difference x y ∈ directions p := by
  intro A hA
  rw [difference_sign, parity_fixed hp sp hx (hd A hA), parity_fixed hp sp hy (hd A hA),
    ← pow_two, hd A hA]

/-- At positive x, the support consists precisely of x translated by the
direction space. In particular the law is constant on that affine space. -/
theorem affine_support (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (hd : DiscreteSpectrum p) {x : V → Bool} (hx : 0 < p x) (y : V → Bool) :
    (0 < p y ↔ difference x y ∈ directions p) ∧
    (0 < p y → p y = p x) := by
  have he (h : difference x y ∈ directions p) : p y = p x := by
    simpa only [toggle_difference] using toggle_invariant h x
  have hm := difference_mem hp sp hd hx (y := y)
  exact ⟨⟨hm, fun h => hx.trans_eq (he h).symm⟩, fun h => he (hm h)⟩

end
end Paper.Empirical.Binary
