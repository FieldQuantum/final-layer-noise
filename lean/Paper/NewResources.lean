import Paper.ReviewIterateDistance

/-!
# arXiv S11. Rounding the two crossing rows from the archived half-error counts

The reported crossings concern the interpolated upper bound, at target 0.1.
An integer-power certificate below checks the *unrounded* log-log interpolation,
including entries whose coarser enclosures straddle a rounding boundary.
-/
set_option autoImplicit false
namespace Paper.NewResources
open Real Paper.Empirical Paper.Empirical.Fit Paper.Empirical.QEC
open Paper.ReviewIterate Paper.ReviewIterate.Crossing
noncomputable section

/-- The archived lists store 100000 times the *scaled* rate. Recover the
dimensionless abscissas and sample counts exactly as given in S11. -/
theorem grids :
    ((grid true).map fun x => 10 * (x:ℚ) / 100000) =
      [0,0.4,0.8,1.2,1.8,2.5,3.5,5.0,7.5,11.0] ∧
    ((grid false).map fun x => 2 * (x:ℚ) / 100000) =
      [0,0.8,1.4,2.0,2.6,3.3,4.2,5.5,7.5] ∧
    (sizes.map fun i => (table i).side) = [16,20,24,28,32,40,48,64] ∧
    (sizes.map fun i => (trace true i).trials) =
      [2048,2048,2048,2048,2048,1024,1024,512] ∧
    (sizes.map fun i => (trace false i).trials) =
      [2048,2048,2048,2048,2048,2048,2048,1024] := by
  decide +kernel

/-- The readout and twirl probabilities are admissible throughout both grids. -/
theorem admissible (g : Bool) (i : Size) (x : ℕ) (hx : x ∈ grid g) :
    axis i x ∈ Set.Icc (0:ℝ) (1/2) ∧
    2 * axis i x ∈ Set.Icc (0:ℝ) 1 ∧
    16 * axis i x / 15 ∈ Set.Icc (0:ℝ) 1 := by
  have hg : ∀ x ∈ grid g, x ≤ 375000 := by cases g <;> decide
  have hn : 256 ≤ sites i := by cases i <;> decide
  have hp : 0 ≤ axis i x := by unfold axis; positivity
  have hv : axis i x ≤ 1/2 := by
    have h₀ : (256:ℝ) ≤ sites i := by exact_mod_cast hn
    have h₁ : (x:ℝ) ≤ 375000 := by exact_mod_cast hg x hx
    rw [axis, div_le_iff₀ (show (0:ℝ) < 100000 * sites i by linarith)]
    linarith
  exact ⟨⟨hp,hv⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- The two rows in units of a thousandth of the scaled rate. -/
def milli : Bool → Size → ℕ
  | true, .l16 => 263
  | true, .l20 => 263
  | true, .l24 => 256
  | true, .l28 => 250
  | true, .l32 => 245
  | true, .l40 => 267
  | true, .l48 => 253
  | true, .l64 => 244
  | false, .l16 => 1475
  | false, .l20 => 1488
  | false, .l24 => 1371
  | false, .l28 => 1375
  | false, .l32 => 1469
  | false, .l40 => 1495
  | false, .l48 => 1509
  | false, .l64 => 1433

private structure Bracket where
  r : ℕ
  s : ℕ
  u : ℕ
  v : ℕ

/-- Each interpolation fraction lies between s/(r+s) and v/(u+v). -/
private def witness : Bool → Size → Bracket
  | true, .l16 => ⟨29,5,11,2⟩
  | true, .l20 => ⟨17,3,11,2⟩
  | true, .l24 => ⟨14,1,13,1⟩
  | true, .l28 => ⟨1,167,0,1⟩
  | true, .l32 => ⟨5,69,1,14⟩
  | true, .l40 => ⟨17,4,4,1⟩
  | true, .l48 => ⟨32,1,24,1⟩
  | true, .l64 => ⟨1,13,4,53⟩
  | false, .l16 => ⟨33,37,8,9⟩
  | false, .l20 => ⟨10,13,16,21⟩
  | false, .l24 => ⟨7,2,38,11⟩
  | false, .l28 => ⟨13,4,42,13⟩
  | false, .l32 => ⟨109,114,18,19⟩
  | false, .l40 => ⟨17,24,12,17⟩
  | false, .l48 => ⟨3,5,28,47⟩
  | false, .l64 => ⟨13,9,95,66⟩

private abbrev Valid (g : Bool) (t : Trace) (w : Bracket) (lo hi : ℕ) :=
  0 < lo ∧ 0 < hi ∧ 0 < w.r+w.s ∧ 0 < w.u+w.v ∧
  (2*t.trials)^(w.r+w.s) ≤ (10*t.first)^w.r * (10*t.second)^w.s ∧
  (10*t.first)^w.u * (10*t.second)^w.v ≤ (2*t.trials)^(w.u+w.v) ∧
  lo^(w.r+w.s) < (t.left g)^w.r * (t.right g)^w.s ∧
  (t.left g)^w.u * (t.right g)^w.v < hi^(w.u+w.v)

private theorem certificates (g : Bool) (i : Size) :
    Valid g (trace g i) (witness g i) (100*milli g i-50) (100*milli g i+50) := by
  cases g <;> cases i <;> decide +kernel

private theorem log_bounds {a b lo hi : ℕ} {w : Bracket} {z : ℝ}
    (ha : 0 < a) (hab : a < b) (hl : 0 < lo)
    (hlz : (w.s:ℝ)/(w.r+w.s : ℕ) ≤ z) (huz : z ≤ (w.v:ℝ)/(w.u+w.v : ℕ))
    (hr : 0 < w.r+w.s) (hu : 0 < w.u+w.v)
    (h₀ : lo^(w.r+w.s) < a^w.r * b^w.s) (h₁ : a^w.u * b^w.v < hi^(w.u+w.v)) :
    log lo < log a + (log b - log a) * z ∧
      log a + (log b - log a) * z < log hi := by
  have hb := ha.trans hab
  have hd := sub_nonneg.mpr (log_lt_log (by positivity : (0:ℝ) < a)
    (by exact_mod_cast hab : (a:ℝ) < b)).le
  constructor
  · have e := Real.log_lt_log (by positivity : 0 < (lo:ℝ)^(w.r+w.s))
      (show (lo:ℝ)^(w.r+w.s) < (a:ℝ)^w.r * (b:ℝ)^w.s by exact_mod_cast h₀)
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at e
    have hrs : (0:ℝ) < (w.r+w.s : ℕ) := by exact_mod_cast hr
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hrs).mp hlz) hd
    apply lt_of_mul_lt_mul_left _ hrs.le
    push_cast at e h ⊢
    linarith only [e,h]
  · have e := Real.log_lt_log (by positivity : 0 < (a:ℝ)^w.u * (b:ℝ)^w.v)
      (show (a:ℝ)^w.u * (b:ℝ)^w.v < (hi:ℝ)^(w.u+w.v) by exact_mod_cast h₁)
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at e
    have huv : (0:ℝ) < (w.u+w.v : ℕ) := by exact_mod_cast hu
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ huv).mp huz) hd
    apply lt_of_mul_lt_mul_left _ huv.le
    push_cast at e h ⊢
    linarith only [e,h]

private theorem scaled_bounds (g : Bool) (i : Size) {w : Bracket} {lo hi : ℕ}
    (h : Valid g (trace g i) w lo hi) :
    lo < 100000 * (sites i : ℝ) * star g i ∧
      100000 * (sites i : ℝ) * star g i < hi := by
  have z := locate g i
  unfold Crossing.star
  generalize trace g i = t at z h ⊢
  obtain ⟨hn,hm,_,_,hfu,hv,hvt,ha,hab,_⟩ := z
  obtain ⟨hl,hh,hr,hu,h₀,h₁,h₂,h₃⟩ := h
  have hfirst : 0 < t.first := by omega
  have hb := ha.trans hab
  have hlow := Figures.fraction_lower (by omega) (hvt.trans hfu) (by omega) hr h₀
  have hhigh := Figures.fraction_upper (by omega) (hvt.trans hfu) (by omega) hu h₁
  have hf : fraction (mean t t.first) (mean t t.second) (1/10) =
      fraction (↑(10 * t.first : ℕ)) (↑(10 * t.second : ℕ)) (↑(2 * t.trials : ℕ)) := by
    rw [← Figures.fraction_scale (a:=↑(10*t.first:ℕ)) (b:=↑(10*t.second:ℕ))
      (t:=↑(2*t.trials:ℕ)) (c:=20*t.trials)
      (by positivity) (by positivity) (by positivity) (by positivity)]
    push_cast
    unfold mean
    congr 1 <;> field_simp <;> ring
  obtain ⟨l,u⟩ := log_bounds (w:=w) ha hab hl hlow hhigh hr hu h₂ h₃
  dsimp only [axis,interpolate]
  rw [hf, ← Real.log_lt_log_iff (by positivity : (0:ℝ) < lo) (by positivity),
    ← Real.log_lt_log_iff (by positivity) (by positivity : (0:ℝ) < hi),
    log_mul (by positivity) (by positivity), log_exp,
    log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  constructor <;> linarith only [l,u]

/-- S11, table after the two noise grids. Both rows round without a tie. -/
theorem crossing_table (g : Bool) (i : Size) :
    |(sites i : ℝ) * star g i - (milli g i : ℝ)/1000| < 1/2000 := by
  obtain ⟨l,u⟩ := scaled_bounds g i (certificates g i)
  have hm : 50 ≤ 100*milli g i := by cases g <;> cases i <;> decide
  rw [Nat.cast_sub hm] at l
  push_cast at l u
  rw [abs_lt]
  constructor <;> linarith only [l,u]

/-- The unscaled interpolation at L=64 also rounds to the printed 5.96e-5. -/
theorem crossing_4096 :
    0.00005955 < star true .l64 ∧ star true .l64 < 0.00005965 := by
  obtain ⟨l,u⟩ := scaled_bounds true .l64 (w:=witness true .l64) (lo:=24392) (hi:=24432)
    (by decide +kernel)
  norm_num [sites,table] at l u
  constructor <;> linarith only [l,u]

/-- The 18 percent statement uses the fitted, rounded coefficients. -/
theorem coefficient_ratio :
    |(0.255:ℝ) / 1.45 - 0.18| < 0.005 ∧
    |average true / average false - 0.18| < 0.005 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fits
  have h : 0 < average false := by linarith
  constructor
  · norm_num [abs_of_neg]
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h]
    linarith

/-- One readout cycle is strictly below the equal-rate budget at a valid odd gate
distance. This uses only the stipulated suppression law and no gate-only scan. -/
theorem readout_budget {Λ : ℚ} {d : ℕ} {p : ℝ} (h : 0 < p)
    (hd : firstReal (gateRate Λ) p d) :
    (cycleRate Λ d : ℝ) ≤ p/d ∧ p/d < p := by
  have h₀ : (3:ℝ) ≤ d := by exact_mod_cast hd.1
  have hp : (0:ℝ) < d := by linarith
  constructor
  · rw [le_div_iff₀ hp,mul_comm]
    simpa only [gateRate,Rat.cast_mul,Rat.cast_natCast] using hd.2.2.1
  · rw [div_lt_iff₀ hp]
    nlinarith

end
end Paper.NewResources
