import Paper.ReviewIterateRegression

/-!
# Stability under rounding of the measured hardware scores

Each mean is given to twelve places after the decimal point. The
logarithm is increasing and its centered weight in the slope has a
known sign. Consequently the two worst fits on the whole rounding
box occur at two specific corners. This argument is independent of
how accurately the underlying hardware means are estimated.
-/

set_option autoImplicit false

namespace Paper.ReviewIterate.Rounding
open Regression Paper.Empirical.Fit Real Finset
variable {I : Type} [Fintype I] [Nonempty I]

def down (x y : I → ℕ) (i : I) : ℕ :=
  if Fintype.card I * x i ≤ total x then 2*y i - 1 else 2*y i + 1

def up (x y : I → ℕ) (i : I) : ℕ :=
  if Fintype.card I * x i ≤ total x then 2*y i + 1 else 2*y i - 1

abbrev Certified (x y : I → ℕ) (lo hi base : ℕ) :=
  (∀ i, 0 < y i) ∧ Cert x (down x y) lo hi base ∧ Cert x (up x y) lo hi base

noncomputable section

def Within (y : I → ℕ) (c : ℕ) (v : I → ℝ) :=
  ∀ i, |v i - means y c i| ≤ 1 / (2 * (c:ℝ))

omit [Fintype I] [Nonempty I] in
theorem within_self (y : I → ℕ) (c : ℕ) : Within y c (means y c) := by
  intro i
  rw [sub_self,abs_zero]
  positivity

variable {x y : I → ℕ} {v : I → ℝ} {c lo hi base : ℕ}

private theorem sign (x : I → ℕ) (i : I) :
    centered (axis x) i ≤ 0 ↔ Fintype.card I * x i ≤ total x := by
  rw [centered,sub_nonpos,avg,le_div_iff₀ (by positivity),mul_comm]
  simp only [axis,← Nat.cast_sum]
  exact_mod_cast Iff.rfl

omit [Fintype I] [Nonempty I] in
private theorem box (hv : Within y c v) (hc : 0 < c) (hy : ∀ i, 0 < y i) (i : I) :
    0 < (↑(2*y i - 1 : ℕ) : ℝ) / (2 * c : ℕ) ∧
    (↑(2*y i - 1 : ℕ) : ℝ) / (2 * c : ℕ) ≤ v i ∧
    v i ≤ (↑(2*y i + 1 : ℕ) : ℝ) / (2 * c : ℕ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (hv i)
  have h := hy i
  have hn : 0 < 2*y i - 1 := by omega
  refine ⟨by positivity,?_⟩
  unfold means at hl hu
  rw [Nat.cast_sub (by omega)]
  push_cast
  rw [sub_div,add_div,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  constructor <;> linarith only [hl,hu]

private theorem products (hv : Within y c v) (hc : 0 < c) (hy : ∀ i, 0 < y i)
    (x : I → ℕ) (i : I) :
    centered (axis x) i * log (means (up x y) (2*c) i) ≤ centered (axis x) i * log (v i) ∧
    centered (axis x) i * log (v i) ≤ centered (axis x) i * log (means (down x y) (2*c) i) := by
  obtain ⟨hp,hl,hu⟩ := box hv hc hy i
  have h₁ := log_le_log hp hl
  have h₂ := log_le_log (hp.trans_le hl) hu
  unfold means up down
  by_cases h : Fintype.card I * x i ≤ total x
  · have hs := (sign x i).mpr h
    rw [if_pos h,if_pos h]
    exact ⟨mul_le_mul_of_nonpos_left h₂ hs,mul_le_mul_of_nonpos_left h₁ hs⟩
  · have hs := (lt_of_not_ge (mt (sign x i).mp h)).le
    rw [if_neg h,if_neg h]
    exact ⟨mul_le_mul_of_nonneg_left h₁ hs,mul_le_mul_of_nonneg_left h₂ hs⟩

private theorem slope_eq (x : I → ℕ) (v : I → ℝ) :
    slope (axis x) v = (∑ i, centered (axis x) i * v i) / spread (axis x) := by
  simp only [slope,show ∀ i, centered v i = v i - avg v from fun _ => rfl,
    mul_sub,sum_sub_distrib,← sum_mul,sum_centered,zero_mul,sub_zero]

theorem corners (hv : Within y c v) (hc : 0 < c) (hy : ∀ i, 0 < y i) (x : I → ℕ) :
    decay (axis x) (means (down x y) (2*c)) ≤ decay (axis x) v ∧
    decay (axis x) v ≤ decay (axis x) (means (up x y) (2*c)) := by
  have hs : 0 ≤ spread (axis x) := sum_nonneg fun _ _ => sq_nonneg _
  simp only [decay,sub_le_sub_iff_left,exp_le_exp,slope_eq]
  exact ⟨div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => (products hv hc hy x i).2) hs,
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => (products hv hc hy x i).1) hs⟩

theorem interval (h : Certified x y lo hi base) (hc : 0 < c) (hv : Within y c v) :
    1 - (base:ℝ) / lo ≤ decay (axis x) v ∧ decay (axis x) v ≤ 1 - (base:ℝ) / hi := by
  have h₂ : 0 < 2*c := by positivity
  obtain ⟨hl,hu⟩ := corners hv hc h.1 x
  exact ⟨(rates h₂ h.2.1).1.trans hl, hu.trans (rates h₂ h.2.2).2⟩

end
end Paper.ReviewIterate.Rounding
