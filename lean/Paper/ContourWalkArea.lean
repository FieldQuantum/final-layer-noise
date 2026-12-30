import Paper.DepthCountPaths

/-!
# Sharp area estimates for surviving walks

The signed area is the line integral of -y dx. Shifting the reference
line to the middle of the traversed vertical range gives a factor two
for loops. A walk returning to an axis has to traverse the vertical
range twice. This argument permits self intersections.
-/
set_option autoImplicit false

namespace Paper.ContourWalk

open DepthCount.Walk DepthCount.Walk.Dir

def high : Path → ℤ
  | [] => 0
  | d :: w => max (high w) (y (d :: w))

def low : Path → ℤ
  | [] => 0
  | d :: w => min (low w) (y (d :: w))

theorem range_at (w : Path) : low w ≤ y w ∧ y w ≤ high w := by
  cases w with
  | nil => decide
  | cons d w => exact ⟨min_le_right _ _,le_max_right _ _⟩

theorem range_origin (w : Path) : low w ≤ 0 ∧ 0 ≤ high w := by
  induction w with
  | nil => decide
  | cons d w ih => exact ⟨(min_le_left _ _).trans ih.1,ih.2.trans (le_max_left _ _)⟩

/-- Before returning, the distance to the initial axis is a permissible
deficit in the twice-traversal estimate. -/
theorem span (w : Path) :
    2 * (high w - low w) ≤ (v w : ℤ) + (y w).natAbs := by
  induction w with
  | nil => decide
  | cons d w ih =>
    obtain ⟨ha,hb⟩ := range_at w
    obtain ⟨hc,hd⟩ := range_origin w
    cases d <;> simp only [high, low, y, v] <;> omega

theorem x_le (w : Path) : (x w).natAbs ≤ h w := by
  induction w with
  | nil => decide
  | cons d w ih => cases d <;> simp only [x,h] <;> omega

theorem centered (w : Path) {a b : ℤ} (ha : a ≤ low w) (hb : high w ≤ b) :
    2 * area w + (a+b) * x w ≤ (b-a) * h w := by
  induction w with
  | nil => simp [x,h,area]
  | cons d w ih =>
    have h₁ := ha.trans (min_le_left _ _)
    have h₂ := (le_max_left _ _).trans hb
    obtain ⟨lo,hi⟩ := range_at w
    specialize ih h₁ h₂
    cases d <;> simp only [x,h,area,Nat.cast_add,Nat.cast_one,mul_add,mul_sub,mul_one] <;>
      omega

theorem hv_area (w : Path) : 4 * (h w : ℤ) * v w ≤ (w.length : ℤ)^2 := by
  rw [← hv, Nat.cast_add]
  nlinarith only [sq_nonneg ((h w : ℤ) - v w)]

theorem arc_area {w : Path} (hy : y w = 0) :
    8 * area w ≤ (w.length : ℤ)^2 := by
  have hr := span w
  simp only [hy, Int.natAbs_zero, Nat.cast_zero, add_zero] at hr
  have hbound := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℤ) (h w))
  have hshift : -((high w - low w) * h w) ≤ (low w + high w) * x w := by
    obtain ⟨hl,hu⟩ := range_origin w
    have h₁ : |low w + high w| ≤ high w - low w := abs_le.mpr (by omega)
    have h₂ : |x w| ≤ (h w : ℤ) := by
      have := x_le w
      exact abs_le.mpr (by omega)
    have h₃ := mul_le_mul h₁ h₂ (abs_nonneg _) (by omega)
    rw [← abs_mul, abs_le] at h₃
    exact h₃.1
  have hc := centered w le_rfl le_rfl
  nlinarith only [hc,hshift,hbound,hv_area w]

theorem loop_area {w : Path} (hx : x w = 0) (hy : y w = 0) :
    16 * area w ≤ (w.length : ℤ)^2 := by
  have hr := span w
  simp only [hy, Int.natAbs_zero, Nat.cast_zero, add_zero] at hr
  have hbound := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℤ) (h w))
  have hc := centered w le_rfl le_rfl
  rw [hx,mul_zero,add_zero] at hc
  nlinarith only [hc,hbound,hv_area w]

theorem loop_even {w : Path} (hx : x w = 0) (hy : y w = 0) :
    Even w.length := by
  have hi := index_eq w
  exact ⟨index w,by omega⟩


/-- At the lowest temperature parameter, the strict survival test already
requires length strictly greater than five quarters of the area factor. -/
theorem length_test {m c k : ℕ} {A : ℤ} (hc : 867 ≤ c) (hk : 0 < k)
    (hA : (k : ℤ) * A ≤ (m : ℤ)^2)
    (hs : (c : ℝ)/1000 * m < (A : ℝ) * Real.log 2) : 5*k < 4*m := by
  by_contra! h
  have h₁ : (867 : ℝ) ≤ c := by exact_mod_cast hc
  have h₂ : (k : ℝ) * A ≤ (m : ℝ)^2 := by exact_mod_cast hA
  have h₃ : 4 * (m : ℝ) ≤ 5 * k := by exact_mod_cast h
  have h₄ := mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg k))
  have h₅ := mul_lt_mul_of_pos_left hs (Nat.cast_pos.mpr hk)
  have h₆ := mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have h₇ := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (sq_nonneg (m : ℝ))
  have h₈ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) m)
  linarith only [h₄,h₅,h₆,h₇,h₈,sq_nonneg (m : ℝ)]

theorem loop_length {c : ℕ} {w : Path} (hc : 867 ≤ c) (hx : x w = 0) (hy : y w = 0)
    (hs : (c : ℝ)/1000 * w.length < (area w : ℝ) * Real.log 2) :
    22 ≤ w.length := by
  have h := length_test hc (by decide : 0 < 16) (loop_area hx hy) hs
  obtain ⟨k,hk⟩ := loop_even hx hy
  omega

theorem arc_length {c : ℕ} {w : Path} (hc : 867 ≤ c) (hy : y w = 0)
    (hs : (c : ℝ)/1000 * w.length < (area w : ℝ) * Real.log 2) :
    11 ≤ w.length := by
  have h := length_test hc (by decide : 0 < 8) (arc_area hy) hs
  omega

end Paper.ContourWalk
