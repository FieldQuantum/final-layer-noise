import Paper.Seeded.BandBudget

/-!
# Polynomial bounds at the arXiv accuracy scale

A witness consists of a positive coefficient and an integer exponent.
Both are fixed before choosing L and ε. The scale 2n/ε, n = L², is
the one used by the sampling theorem, including its full-history branch.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnGrowth

open Real Paper.Seeded.FinitePrecision Paper.Seeded.AdaptiveWindow Paper.Seeded.BandBudget

def Poly (f : ℕ → ℝ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ r : ℕ, ∀ (L : ℕ) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
    (↑(f L ε) : ℝ) ≤ C * (2 * ↑(L*L) / ε)^r

variable {f g : ℕ → ℝ → ℕ} {K : ℝ}

theorem Poly.add (hf : Poly f) (hg : Poly g) :
    Poly (fun L ε => f L ε + g L ε) := by
  obtain ⟨C,hC,r,hr⟩ := hf
  obtain ⟨D,hD,s,hs⟩ := hg
  refine ⟨C+D,by positivity,max r s,?_⟩
  intro L ε hL he he'
  have hx := (scale_gt_one (show 1 ≤ L*L by nlinarith) he he').le
  rw [Nat.cast_add, add_mul]
  exact add_le_add ((hr L ε hL he he').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (le_max_left _ _)) hC.le))
    ((hs L ε hL he he').trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (le_max_right _ _)) hD.le))

theorem Poly.mul (hf : Poly f) (hg : Poly g) :
    Poly (fun L ε => f L ε * g L ε) := by
  obtain ⟨C,hC,r,hr⟩ := hf
  obtain ⟨D,hD,s,hs⟩ := hg
  refine ⟨C*D,by positivity,r+s,?_⟩
  intro L ε hL he he'
  rw [Nat.cast_mul, pow_add, mul_mul_mul_comm C D]
  exact mul_le_mul (hr L ε hL he he') (hs L ε hL he he') (by positivity) (by positivity)

theorem Poly.pow (hf : Poly f) (n : ℕ) :
    Poly (fun L ε => f L ε ^ n) := by
  obtain ⟨C,hC,r,hr⟩ := hf
  refine ⟨C^n,by positivity,r*n,?_⟩
  intro L ε hL he he'
  rw [Nat.cast_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hr L ε hL he he') n

theorem poly_const (n : ℕ) : Poly (fun _ _ => n) := by
  refine ⟨n+1,by positivity,0,?_⟩
  intro L ε _ _ _
  rw [pow_zero, mul_one]
  linarith

theorem poly_side : Poly (fun L _ => L) := by
  refine ⟨1,one_pos,1,?_⟩
  intro L ε hL he he'
  rw [one_mul, pow_one, le_div_iff₀ he, Nat.cast_mul]
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  nlinarith

theorem poly_bits : Poly (fun L ε => coinBits (L*L) (ε/2)) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨3+1/log 2,by positivity,1,?_⟩
  intro L ε hL he he'
  apply (coin_bits_log (show 1 ≤ L*L by nlinarith) he he').trans
  have hx := scale_gt_one (show 1 ≤ L*L by nlinarith) he he'
  rw [pow_one, add_mul, one_div, inv_mul_eq_div]
  exact add_le_add (by linarith) (div_le_div_of_nonneg_right
    ((log_le_sub_one_of_pos (by linarith : 0 < 2 * (↑(L*L) : ℝ) / ε)).trans
      (sub_le_self _ zero_le_one)) h2.le)

theorem poly_window (hK : 0 < K) :
    Poly (fun L ε => window L (K * log (2 * ↑(L*L) / ε))) := by
  refine ⟨4 * (K+1),by positivity,1,?_⟩
  intro L ε hL he he'
  have hx := scale_gt_one (show 1 ≤ L*L by nlinarith) he he'
  apply (window_le L (mul_nonneg hK.le (log_nonneg hx.le))).trans
  have hlog := log_le_sub_one_of_pos (zero_lt_one.trans hx)
  rw [pow_one]
  nlinarith

/-- One paired output label for every reserved gate slot. -/
theorem poly_alphabet (hK : 0 < K) (d : ℕ) :
    Poly (fun L ε => 16 ^ (d * (window L (K * log (2 * ↑(L*L) / ε)) + 2*d + 1))) := by
  refine ⟨exp (log 16 * d * (5 + 2 * d)), exp_pos _, ⌈log 16 * d * (4*K)⌉₊, ?_⟩
  intro L ε hL he he'
  have hx := scale_gt_one (show 1 ≤ L*L by nlinarith) he he'
  refine le_trans ?_ (strip_factor (log_nonneg (by norm_num : (1:ℝ) ≤ 16)) hK.le hx.le L d)
  let w := window L (K * log (2 * ↑(L*L) / ε))
  have h := exp_nat_mul (log 16) (d * (w + 2*d + 1))
  rw [exp_log (by norm_num : (0:ℝ) < 16)] at h
  rw [Nat.cast_pow, Nat.cast_ofNat, ← h, exp_le_exp]
  unfold w
  push_cast
  exact le_of_eq (by ring)

end Paper.Seeded.ColumnGrowth
