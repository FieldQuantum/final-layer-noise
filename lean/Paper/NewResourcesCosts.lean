import Paper.RouteStatisticsExamples
import Paper.EmpiricalParity
import Paper.EmpiricalTable

/-!
# arXiv S11. The plotted cost at the first measured window crossing

Integer powers enclose the interpolated width and its work estimate separately.
The cost uses the unrounded interpolant, not its two-decimal display value.
The resource proxy counts one multiply-add per entry per column update.
-/
set_option autoImplicit false
namespace Paper.NewResources
open Paper.ReviewIterate Paper.ReviewIterate.Windows Paper.Empirical.Fit
open Paper.RouteStatistics
noncomputable section

private def power (a b : ℕ) := 3072^b * 2^(20*b + 8*a)

private theorem work_power (a b : ℕ) (h : 0 < b) :
    work 192 (a / (b:ℝ)) ^ b = (power a b : ℝ) := by
  rw [work, if_pos rfl, mul_pow,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (20 + 8 * (a/(b:ℝ))) * b = ((20*b + 8*a : ℕ):ℝ) by
      push_cast; field_simp, Real.rpow_natCast]
  unfold power
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [Nat.cast_ofNat, show (16:ℝ) * 192 = 3072 by norm_num]

private theorem cost_interval {x : ℝ} {a b c d lo hi : ℕ} (hb : 0 < b) (hd : 0 < d)
    (ha : a/(b:ℝ) ≤ x) (hc : x ≤ c/(d:ℝ))
    (hl : lo^b < power a b) (hh : power c d < hi^d) :
    (lo:ℝ) < work 192 x ∧ work 192 x < (hi:ℝ) := by
  have hp (z : ℝ) : 0 ≤ work 192 z := by unfold work; positivity
  constructor
  · refine lt_of_lt_of_le ?_ (work_mono 192 ha)
    apply (pow_lt_pow_iff_left₀ (by positivity) (hp _) hb.ne').mp
    rw [work_power _ _ hb]
    exact_mod_cast hl
  · refine lt_of_le_of_lt (work_mono 192 hc) ?_
    apply (pow_lt_pow_iff_left₀ (hp _) (by positivity) hd.ne').mp
    rw [work_power _ _ hd]
    exact_mod_cast hh

private abbrev Test (k r s u v lo hi : ℕ) :=
  let t := exampleTrial k
  let a := t.left .center
  let b := t.right .center
  t.idx .center ≠ 0 ∧ a.w < b.w ∧ 0 < b.m ∧ b.m < a.m ∧ 0 < t.target ∧
  0 < r+s ∧ 0 < u+v ∧
  t.target^(r+s) ≤ a.m^r * b.m^s ∧ a.m^u * b.m^v ≤ t.target^(u+v) ∧
  lo^(r+s) < power (a.w*r+b.w*s) (r+s) ∧ power (a.w*u+b.w*v) (u+v) < hi^(u+v)

private theorem interpolation_bounds {k r s u v lo hi : ℕ} (h : Test k r s u v lo hi) :
    let a := ((exampleTrial k).left .center).w
    let b := ((exampleTrial k).right .center).w
    (↑(a*r+b*s:ℕ) / ↑(r+s:ℕ) ≤ (exampleTrial k).width .center ∧
     (exampleTrial k).width .center ≤ ↑(a*u+b*v:ℕ) / ↑(u+v:ℕ)) ∧
    ((lo:ℝ) < costAt k .center ∧ costAt k .center < (hi:ℝ)) := by
  obtain ⟨hn,hw,hb,hba,ht,hr,hu,hl,hh,hlo,hhi⟩ := h
  have hz := hb.trans hba
  have lf := Figures.fraction_lower hb hba ht hr hl
  have uf := Figures.fraction_upper hb hba ht hu hh
  intro a b
  have h₀ : (0:ℝ) < (r+s : ℕ) := by exact_mod_cast hr
  have h₁ : (0:ℝ) < (u+v : ℕ) := by exact_mod_cast hu
  have hp : (0:ℝ) ≤ (b:ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hw.le)
  have lw := mul_le_mul_of_nonneg_left ((div_le_iff₀ h₀).mp lf) hp
  have uw := mul_le_mul_of_nonneg_left ((le_div_iff₀ h₁).mp uf) hp
  have bounds : (↑(a*r+b*s:ℕ) / ↑(r+s:ℕ) ≤ (exampleTrial k).width .center ∧
      (exampleTrial k).width .center ≤ ↑(a*u+b*v:ℕ) / ↑(u+v:ℕ)) := by
    rw [Trial.width, if_neg hn, interpolate, score, score, value, value, Trial.goal,
      Figures.fraction_scale (by positivity) (by positivity) (by positivity) (by positivity),
      div_le_iff₀ h₀, le_div_iff₀ h₁]
    unfold a b at lw uw ⊢
    push_cast at lw uw ⊢
    constructor <;> linarith only [lw,uw]
  exact ⟨bounds,cost_interval hr hu bounds.1 bounds.2 hlo hhi⟩

/-- S11, k=8. The first crossing rounds to 3.15 and its proxy to 1.22·10^17. -/
theorem eight :
    |(exampleTrial 8).width .center - 3.15| < 0.005 ∧
    |costAt 8 .center / 10^17 - 1.22| < 0.005 := by
  obtain ⟨⟨l,u⟩,l',u'⟩ := interpolation_bounds (k:=8) (r:=29) (s:=5) (u:=52) (v:=9)
    (lo:=1215*10^14) (hi:=1225*10^14) (by decide +kernel)
  rw [show ((exampleTrial 8).left .center).w = 3 by decide +kernel,
      show ((exampleTrial 8).right .center).w = 4 by decide +kernel] at l u
  norm_num at l u l' u'
  rw [abs_lt, abs_lt]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [l,u,l',u']

/-- S11, k=4. The first crossing rounds to 5.19 and its proxy to 1.03·10^22. -/
theorem four :
    |(exampleTrial 4).width .center - 5.19| < 0.005 ∧
    |costAt 4 .center / 10^22 - 1.03| < 0.005 := by
  obtain ⟨⟨l,u⟩,l',u'⟩ := interpolation_bounds (k:=4) (r:=59) (s:=87) (u:=21) (v:=31)
    (lo:=1025*10^19) (hi:=1035*10^19) (by decide +kernel)
  rw [show ((exampleTrial 4).left .center).w = 4 by decide +kernel,
      show ((exampleTrial 4).right .center).w = 6 by decide +kernel] at l u
  norm_num at l u l' u'
  rw [abs_lt, abs_lt]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [l,u,l',u']

open Paper.Empirical.Cuts

/-- There is a common pair of full, unclipped interior rows with both parities
for the wide-strip hypotheses in S11. -/
theorem bulk {L w : ℕ} (h : w+8 < L) :
    ∃ r : ℕ, w+1 ≤ r ∧ r+4 ≤ L ∧
      parityMean L r w [true] = 16 + 4*(w:ℝ) ∧
      parityMean L r w [false,true] = 20 + 8*(w:ℝ) :=
  ⟨w+1, le_rfl, by omega, parity_four le_rfl (by omega), parity_six le_rfl (by omega)⟩

/-- The plotted estimate exponentiates the mean cut width. Even well inside a
strip, averaging individual dense entry counts can be more expensive. -/
theorem parity_proxy :
    width 12 4 1 [true] = 16 ∧ width 12 5 1 [true] = 24 ∧
    parityMean 12 4 1 [true] = 20 ∧
    16 * (2 ^ width 12 4 1 [true] + 2 ^ width 12 5 1 [true]) = (257 * 2^20 : ℕ) := by
  have h (r : ℕ) (hr : r < 12) : width 12 r 1 [true] = count 12 r .d4w1 :=
    width_count (by decide) hr .d4w1
  rw [h 4 (by decide),h 5 (by decide),parity_four (by decide) (by decide)]
  exact ⟨by decide,by decide,by norm_num,by decide⟩

end
end Paper.NewResources
