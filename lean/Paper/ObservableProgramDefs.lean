import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
# Finite-seed trace estimation for arbitrary product measurements

This file implements a common-denominator dyadic evaluation of the
observable followed by integer accumulation. The sample program and observable evaluator are parameters.
-/

set_option autoImplicit false
namespace Paper.ObservableProgram

open Finset

variable {R X : Type*} {m : ℕ}

/-- Numerator of the exact sum of the M supplied dyadic values. -/
def numerator (run : R → X) (g : X → ℤ) (r : Fin m → R) : ℤ :=
  ∑ i, g (run (r i))

def denominator (b m : ℕ) : ℕ := 2^b * m

/-- The estimator uses M seed words, M calls of the sample program, and
M evaluations of g. The final ratio can be returned as two integers. -/
def estimate (run : R → X) (b : ℕ) (g : X → ℤ) (r : Fin m → R) : ℚ :=
  (numerator run g r : ℚ) / denominator b m

theorem denominator_pos (b : ℕ) (hm : 0 < m) : 0 < denominator b m :=
  Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hm

noncomputable section

def value (b : ℕ) (g : X → ℤ) (x : X) : ℝ := (g x : ℝ) / (2:ℝ)^b


end
end Paper.ObservableProgram
