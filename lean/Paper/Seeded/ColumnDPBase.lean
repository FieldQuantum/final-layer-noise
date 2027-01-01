import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Integer bounds for a column contraction

The l¹ size of a Gaussian integer controls its two signed components
and is submultiplicative. These lemmas also apply to a product stopped
at any subset of the factors.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnDP

open Finset

def size (z : GaussianInt) : ℕ := z.re.natAbs + z.im.natAbs

@[simp] theorem size_zero : size 0 = 0 := rfl
@[simp] theorem size_one : size 1 = 1 := rfl

theorem components (z : GaussianInt) :
    z.re.natAbs ≤ size z ∧ z.im.natAbs ≤ size z := by
  unfold size
  omega

theorem size_add (z w : GaussianInt) : size (z+w) ≤ size z + size w := by
  unfold size
  rw [Zsqrtd.add_re, Zsqrtd.add_im]
  have hr := Int.natAbs_add_le z.re w.re
  have hi := Int.natAbs_add_le z.im w.im
  omega

theorem size_mul (z w : GaussianInt) : size (z*w) ≤ size z * size w := by
  unfold size
  rw [Zsqrtd.mul_re, Zsqrtd.mul_im]
  refine (Nat.add_le_add (Int.natAbs_add_le _ _) (Int.natAbs_add_le _ _)).trans ?_
  simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_one, one_mul]
  exact le_of_eq (by ring)

/-- Four signed products used by a complex multiply are individually bounded,
even in the presence of cancellation. -/
theorem scalar_products (z w : GaussianInt) :
    max z.re.natAbs z.im.natAbs * max w.re.natAbs w.im.natAbs ≤ size z * size w :=
  Nat.mul_le_mul (max_le_iff.mpr (components z)) (max_le_iff.mpr (components w))

variable {ι : Type*} {s : Finset ι} {f : ι → GaussianInt} {B : ℕ}

theorem size_prod (s : Finset ι) (f : ι → GaussianInt) :
    size (∏ i ∈ s, f i) ≤ ∏ i ∈ s, size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (size_mul _ _).trans (Nat.mul_le_mul_left _ ih)

theorem size_prod_le (h : ∀ i ∈ s, size (f i) ≤ B) :
    size (∏ i ∈ s, f i) ≤ B ^ s.card := by
  refine (size_prod _ _).trans ?_
  simpa using (prod_le_prod' h)

end Paper.Seeded.ColumnDP
