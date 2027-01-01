import Paper.PivotApprox

/-!
# Word bounds for the integer pivot

The bounds here also cover a zero input vector. Numerical closeness is a
separate assertion for a positive pivot.
-/

set_option autoImplicit false
namespace Paper.PivotApprox

def width (n r : ℕ) : ℕ := n+r+16

variable {w n : ℕ} {a b c u0 x y : ℤ}

theorem add_size (ha : a.natAbs < 2^w) (hb : b.natAbs < 2^w) :
    (a+b).natAbs < 2^(w+1) := by
  rw [pow_succ]
  exact (Int.natAbs_add_le a b).trans_lt (by omega)

theorem shift_size (k : ℕ) (ha : a.natAbs < 2^w) :
    ((2 : ℤ)^k * a).natAbs < 2^(w+k) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add, Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_right ha (by positivity)

theorem sum_squares (a b c : ℤ) :
    (a*a + b*b + c*c).toNat =
      a.natAbs*a.natAbs + b.natAbs*b.natAbs + c.natAbs*c.natAbs := by
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (by nlinarith)]
  simp only [Int.ofNat_add, Int.ofNat_mul, Int.natAbs_mul_self']

theorem square_size (ha : a.natAbs < 2^w) : a.natAbs*a.natAbs < 2^(2*w) := by
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt ha ha

theorem norm_size (ha : a.natAbs < 2^w) (hb : b.natAbs < 2^w)
    (hc : c.natAbs < 2^w) :
    (normFloor a b c).natAbs < 2^(w+1) := by
  rw [normFloor,Int.natAbs_natCast,Nat.sqrt_lt',sum_squares,← pow_mul,
    show (w+1)*2 = 2*w+2 by omega,pow_succ,pow_succ]
  have := square_size ha
  have := square_size hb
  have := square_size hc
  omega

theorem shifted_sizes (r : ℕ) (hu : u0.natAbs < 2^n) (hx : x.natAbs < 2^n)
    (hy : y.natAbs < 2^n) :
    (scale r*u0).natAbs < 2^(n+r+9) ∧
      (cross r x).natAbs < 2^(n+r+9) ∧ (cross r y).natAbs < 2^(n+r+9) := by
  have hc (z : ℤ) (hz : z.natAbs < 2^n) : (cross r z).natAbs < 2^(n+r+9) := by
    rw [cross,scale,← pow_succ',Nat.add_assoc]
    exact shift_size (r+9) hz
  exact ⟨(shift_size (r+8) hu).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    hc _ hx,hc _ hy⟩

theorem widen (ha : a.natAbs < 2^w) (hwn : w ≤ n) : a.natAbs < 2^n :=
  ha.trans_le (Nat.pow_le_pow_right (by decide) hwn)

/-- One width suffices for the entire three-vector, both square-root outputs,
and the approximate denominator. Squares use double width with two carry bits. -/
theorem pivot_sizes (r : ℕ) (hu : u0.natAbs < 2^n) (hx : x.natAbs < 2^n)
    (hy : y.natAbs < 2^n) :
    let w := width n r
    (scale r*u0).natAbs < 2^w ∧
    (cross r x).natAbs < 2^w ∧ (cross r y).natAbs < 2^w ∧
    (normFloor (scale r*u0) (cross r x) (cross r y)).natAbs < 2^w ∧
    (lead r u0 x y).natAbs < 2^w ∧ (den r u0 x y).natAbs < 2^w := by
  obtain ⟨ha,hb,hc⟩ := shifted_sizes r hu hx hy
  have hf := norm_size ha hb hc
  have hl := add_size hf (widen ha (Nat.le_succ _))
  have hd := norm_size hl (widen hb (by omega)) (widen hc (by omega))
  unfold width
  exact ⟨widen ha (by omega),widen hb (by omega),widen hc (by omega),widen hf (by omega),
    widen hl (by omega),widen hd (by omega)⟩

private theorem numerator_size {r : ℕ} {a m : ℝ} {z : ℤ} (hm : 0 < m)
    (ha : |a| ≤ m) (he : |a/m - (z : ℝ)/2^(r+1)| ≤ 1/2^(r+1)) :
    z.natAbs < 2^(r+2) := by
  have hp : 1 < (2 : ℝ)^(r+1) := one_lt_pow₀ (by norm_num) (by omega)
  have hq : (0 : ℝ) < 2^(r+1) := zero_lt_one.trans hp
  have he' : |(z : ℝ)/2^(r+1)| ≤ 1 + 1/2^(r+1) := by
    have hc : |a/m| ≤ 1 := by rw [abs_div, abs_of_pos hm]; exact (div_le_one hm).mpr ha
    have ht := abs_add_le (a/m) (-(a/m - (z : ℝ)/2^(r+1)))
    rw [abs_neg, show a/m + -(a/m - (z : ℝ)/2^(r+1)) = (z : ℝ)/2^(r+1) by ring] at ht
    exact ht.trans (add_le_add hc he)
  rw [abs_div,abs_of_pos hq,div_le_iff₀ hq,add_mul,div_mul_cancel₀ _ hq.ne'] at he'
  have hz : |(z : ℝ)| < 2^(r+2) := by rw [pow_succ]; linarith
  have hz' : |z| < (2 : ℤ)^(r+2) := by exact_mod_cast hz
  exact_mod_cast (show (z.natAbs : ℤ) < (2 : ℤ)^(r+2) by simpa using hz')

theorem approx_size (r : ℕ) (hu : 0 ≤ u0) (hg : 0 < gap u0 x y) :
    let z := approx r u0 x y
    z.1.natAbs < 2^(r+2) ∧ z.2.1.natAbs < 2^(r+2) ∧ z.2.2.natAbs < 2^(r+2) := by
  have hm := zero_lt_one.trans_le (length_one hu hg)
  obtain ⟨ha,hb,hc⟩ := length_bounds u0 x y
  obtain ⟨he,hf,hh⟩ := approx_spec r hu hg
  exact ⟨numerator_size hm ha he,numerator_size hm hb hf,numerator_size hm hc hh⟩

end Paper.PivotApprox
