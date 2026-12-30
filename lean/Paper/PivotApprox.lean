import Paper.RotationTableArithmetic
import Mathlib.Data.Nat.Sqrt

/-!
# Integer approximation of the nondegenerate qubit pivot

The input is a nonnegative diagonal difference and the two components of
the off-diagonal entry. The common input denominator cancels out of all
three ratios. We scale by a power of two, take two integer square roots,
then perform three nearest-integer divisions. The estimates hold for every
positive gap of the input integer matrix.
-/

set_option autoImplicit false

namespace Paper.PivotApprox

/-- Seven guard bits beyond the requested component grid. -/
def scale (r : ℕ) : ℤ := 2^(r+8)

def cross (r : ℕ) (x : ℤ) : ℤ := 2 * scale r * x

def normFloor (a b c : ℤ) : ℤ := Nat.sqrt (a*a + b*b + c*c).toNat

def lead (r : ℕ) (u0 x y : ℤ) : ℤ :=
  normFloor (scale r*u0) (cross r x) (cross r y) + scale r*u0

def den (r : ℕ) (u0 x y : ℤ) : ℤ :=
  normFloor (lead r u0 x y) (cross r x) (cross r y)

def roundRatio (r : ℕ) (h t : ℤ) : ℤ :=
  RotationTable.nearest h (2 * 2^(r+1) * t)

/-- The three numerators of the approximate normalized pivot, all with
denominator `2^(r+1)`. Only integer operations are used. -/
def approx (r : ℕ) (u0 x y : ℤ) : ℤ × ℤ × ℤ :=
  let a := lead r u0 x y
  let b := cross r x
  let c := cross r y
  let h := normFloor a b c
  (roundRatio r h a, roundRatio r h b, roundRatio r h c)

noncomputable section

def gap (u0 x y : ℤ) : ℝ :=
  Real.sqrt ((u0 : ℝ)^2 + 4*((x : ℝ)^2 + (y : ℝ)^2))

def top (u0 x y : ℤ) : ℝ := gap u0 x y + u0

def length (u0 x y : ℤ) : ℝ :=
  Real.sqrt ((top u0 x y)^2 + 4*((x : ℝ)^2 + (y : ℝ)^2))

private def norm3 (a b c : ℝ) : ℝ := Real.sqrt (a^2 + b^2 + c^2)

private theorem norm3_scaled {k : ℝ} (hk : 0 ≤ k) (a b c : ℝ) :
    norm3 (k*a) (k*b) (k*c) = k * Real.sqrt (a^2 + b^2 + c^2) := by
  unfold norm3
  rw [show (k*a)^2 + (k*b)^2 + (k*c)^2 = k^2 * (a^2 + b^2 + c^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk]

private theorem normFloor_spec (a b c : ℤ) :
    (normFloor a b c : ℝ) ≤ norm3 a b c ∧
    norm3 a b c ≤ (normFloor a b c : ℝ) + 1 := by
  let n := (a*a + b*b + c*c).toNat
  have he : (n : ℝ) = (a : ℝ)^2 + (b : ℝ)^2 + (c : ℝ)^2 := by
    have hp : 0 ≤ a*a + b*b + c*c := by nlinarith
    rw [show (n : ℝ) = ((n : ℤ) : ℝ) by simp, Int.toNat_of_nonneg hp]
    push_cast
    ring
  unfold norm3
  rw [← he]
  change (↑(↑n.sqrt : ℤ) : ℝ) ≤ Real.sqrt n ∧ Real.sqrt n ≤ (↑(↑n.sqrt : ℤ) : ℝ) + 1
  rw [Int.cast_natCast]
  refine ⟨Real.le_sqrt_of_sq_le ?_, (Real.sqrt_le_left (by positivity)).mpr ?_⟩
  · exact_mod_cast Nat.sqrt_le' n
  · exact_mod_cast (Nat.lt_succ_sqrt' n).le

/-- Changing the first coordinate by at most one changes the length by at most one. -/
private theorem norm3_increment {a d : ℝ} (ha : 0 ≤ a) (had : a ≤ d) (hda : d ≤ a+1)
    (b c : ℝ) : norm3 a b c ≤ norm3 d b c ∧ norm3 d b c ≤ norm3 a b c + 1 := by
  have h₀ : a ≤ norm3 a b c :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg b,sq_nonneg c])
  have hs : (norm3 a b c)^2 = a^2 + b^2 + c^2 := Real.sq_sqrt (by positivity)
  constructor
  · exact Real.sqrt_le_sqrt (by nlinarith)
  · refine (Real.sqrt_le_left (by linarith)).mpr ?_
    nlinarith [pow_le_pow_left₀ (ha.trans had) hda 2]

variable {u0 x y : ℤ}

theorem gap_one (hg : 0 < gap u0 x y) : 1 ≤ gap u0 x y := by
  have hi : (0 : ℤ) < u0^2 + 4*(x^2+y^2) := by exact_mod_cast (Real.sqrt_pos.mp hg)
  have hj : (1 : ℤ) ≤ u0^2 + 4*(x^2+y^2) := by omega
  apply Real.le_sqrt_of_sq_le
  rw [one_pow]
  exact_mod_cast hj

theorem length_bounds (u0 x y : ℤ) :
    |top u0 x y| ≤ length u0 x y ∧
    |2*(x : ℝ)| ≤ length u0 x y ∧ |2*(y : ℝ)| ≤ length u0 x y := by
  have hu := sq_nonneg (top u0 x y)
  have hx := sq_nonneg (x : ℝ)
  have hy := sq_nonneg (y : ℝ)
  exact ⟨Real.abs_le_sqrt (by nlinarith), Real.abs_le_sqrt (by nlinarith),
    Real.abs_le_sqrt (by nlinarith)⟩

theorem length_one (hu : 0 ≤ u0) (hg : 0 < gap u0 x y) : 1 ≤ length u0 x y := by
  have hu₀ : (0 : ℝ) ≤ u0 := by exact_mod_cast hu
  have ht : 1 ≤ top u0 x y := (gap_one hg).trans (le_add_of_nonneg_right hu₀)
  exact ht.trans ((le_abs_self _).trans (length_bounds u0 x y).1)

theorem cross_cast (r : ℕ) (x : ℤ) :
    (cross r x : ℝ) = (scale r : ℝ) * (2*(x : ℝ)) := by
  simp only [cross,Int.cast_mul,Int.cast_ofNat]
  ring

theorem scale_cast (r : ℕ) : (scale r : ℝ) = 128 * (2 : ℝ)^(r+1) := by
  rw [scale,Int.cast_pow,Int.cast_ofNat,show r+8 = 7+(r+1) by omega,pow_add]
  norm_num

theorem lead_bounds (r : ℕ) (u0 x y : ℤ) :
    (lead r u0 x y : ℝ) ≤ (scale r : ℝ) * top u0 x y ∧
    (scale r : ℝ) * top u0 x y ≤ (lead r u0 x y : ℝ) + 1 := by
  have hk : 0 ≤ (scale r : ℝ) := by rw [scale_cast]; positivity
  have h := normFloor_spec (scale r*u0) (cross r x) (cross r y)
  rw [Int.cast_mul,cross_cast,cross_cast,norm3_scaled hk,
    show (u0 : ℝ)^2 + (2*(x : ℝ))^2 + (2*(y : ℝ))^2 =
      (u0 : ℝ)^2 + 4*((x : ℝ)^2 + (y : ℝ)^2) by ring] at h
  unfold lead top gap
  rw [Int.cast_add,Int.cast_mul]
  constructor <;> linarith only [h.1,h.2]

theorem den_bounds (r : ℕ) (hu : 0 ≤ u0) (x y : ℤ) :
    (den r u0 x y : ℝ) ≤ (scale r : ℝ) * length u0 x y ∧
    (scale r : ℝ) * length u0 x y ≤ (den r u0 x y : ℝ) + 2 := by
  have hk : 0 ≤ (scale r : ℝ) := by rw [scale_cast]; positivity
  have hl : 0 ≤ (lead r u0 x y : ℝ) := by
    unfold lead normFloor scale
    positivity
  obtain ⟨hle,hge⟩ := lead_bounds r u0 x y
  have h := norm3_increment hl hle hge (↑(cross r x)) (↑(cross r y))
  have he : norm3 ((scale r : ℝ)*top u0 x y) (cross r x) (cross r y) =
      (scale r : ℝ)*length u0 x y := by
    rw [cross_cast,cross_cast,norm3_scaled hk,length]
    congr 2
    ring
  rw [he] at h
  have hd := normFloor_spec (lead r u0 x y) (cross r x) (cross r y)
  unfold den
  exact ⟨hd.1.trans h.1, by linarith only [h.2,hd.2]⟩

theorem den_lower (r : ℕ) (hu : 0 ≤ u0) (hg : 0 < gap u0 x y) :
    6 * (2 : ℝ)^(r+1) ≤ den r u0 x y := by
  have h := (den_bounds r hu x y).2
  rw [scale_cast] at h
  have hd := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r+1)
  nlinarith only [h,hd,mul_le_mul_of_nonneg_left (length_one hu hg)
    (show 0 ≤ (2 : ℝ)^(r+1) by positivity)]

private theorem perturbation {a m k t h D : ℝ} (hm : 0 < m)
    (ha : |a| ≤ m) (hd : 0 < D) (hh : 6*D ≤ h)
    (ht : |k*a - t| ≤ 1) (he : |h-k*m| ≤ 2) :
    |a/m - t/h| ≤ 1/(2*D) := by
  have hp : 0 < h := by linarith
  have hc : |a/m| ≤ 1 := by
    rw [abs_div,abs_of_pos hm]
    exact (div_le_one hm).mpr ha
  have hi : a/m - t/h = ((a/m)*(h-k*m) + (k*a-t))/h := by
    field_simp
    ring
  rw [hi,abs_div,abs_of_pos hp]
  apply le_trans (b := 3/h)
  · apply div_le_div_of_nonneg_right _ hp.le
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [ht,mul_le_mul hc he (abs_nonneg _) zero_le_one]
  · rw [div_le_div_iff₀ hp (by positivity)]
    linarith

theorem roundRatio_error (r : ℕ) {h : ℤ} (hh : 0 < h) (t : ℤ) :
    |(t : ℝ) / h - (roundRatio r h t : ℝ) / 2^(r+1)| ≤ 1/(2*2^(r+1)) := by
  have hc : (0 : ℝ) < h := by exact_mod_cast hh
  have he := RotationTable.nearest_real hh (2*2^(r+1)*t)
    (by positivity : (0 : ℝ) < 2^(r+1))
  rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_ofNat,
    show 2 * (2 : ℝ)^(r+1) * t / (2*h*2^(r+1)) = (t : ℝ) / h by field_simp; ring] at he
  exact he

private theorem component (r : ℕ) (hu : 0 ≤ u0) (hg : 0 < gap u0 x y)
    {a : ℝ} {t : ℤ} (ha : |a| ≤ length u0 x y)
    (ht : |(scale r : ℝ)*a - (t : ℝ)| ≤ 1) :
    |a/length u0 x y - (roundRatio r (den r u0 x y) t : ℝ) / 2^(r+1)| ≤
      1/2^(r+1) := by
  have hd := den_lower r hu hg
  have hp : (0 : ℝ) < den r u0 x y := lt_of_lt_of_le (by positivity) hd
  have he := den_bounds r hu x y
  have hm := zero_lt_one.trans_le (length_one hu hg)
  have h₁ := perturbation hm ha (by positivity) hd ht (abs_le.mpr
    ⟨by linarith only [he.2], by linarith only [he.1]⟩)
  have h₂ := roundRatio_error r (show 0 < den r u0 x y by exact_mod_cast hp) t
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Absolute component errors for the normalized pivot. The signs of x
and y are unrestricted. No gap-dependent precision parameter is needed. -/
theorem approx_spec (r : ℕ) {u0 x y : ℤ} (hu : 0 ≤ u0) (hg : 0 < gap u0 x y) :
    let z := approx r u0 x y
    let m := length u0 x y
    |top u0 x y/m - (z.1 : ℝ)/2^(r+1)| ≤ 1/2^(r+1) ∧
    |2*(x : ℝ)/m - (z.2.1 : ℝ)/2^(r+1)| ≤ 1/2^(r+1) ∧
    |2*(y : ℝ)/m - (z.2.2 : ℝ)/2^(r+1)| ≤ 1/2^(r+1) := by
  obtain ⟨ht,hx,hy⟩ := length_bounds u0 x y
  obtain ⟨he,hf⟩ := lead_bounds r u0 x y
  exact ⟨component r hu hg (t := lead r u0 x y) ht
      (abs_le.mpr ⟨by linarith only [he], by linarith only [hf]⟩),
    component r hu hg (t := cross r x) hx (by rw [cross_cast,sub_self,abs_zero]; norm_num),
    component r hu hg (t := cross r y) hy (by rw [cross_cast,sub_self,abs_zero]; norm_num)⟩

end
end Paper.PivotApprox
