import Paper.LabelWordsCore
import Paper.Heterogeneous

/-!
# The five dyadic label counts of SM S7

Input eigenvalue numerators can be signed. We clip them on the integer
scale before taking the minimum of the local rate numerators. One integer
division per site splits common replacements between zero and one. The
remaining two replacement counts are differences, preserving both the
exact word budget and the two marginal replacement counts. The proof
of stability works in word units and also covers a zero rounded rate.
-/

set_option autoImplicit false

namespace Paper.LabelCounts
open Finset FinalLayer Paper.ChannelsConcrete Paper.LabelWords Paper.Heterogeneous

/-- Clip an integer to the available number of words. -/
def clip (D : ℕ) (z : ℤ) : ℕ := min z.toNat D

theorem clip_le (D : ℕ) (z : ℤ) : clip D z ≤ D := min_le_right _ _

theorem clip_mono (D : ℕ) {x y : ℤ} (h : x ≤ y) : clip D x ≤ clip D y :=
  min_le_min (Int.toNat_le_toNat h) le_rfl

/-- Word counts for a total of `D` words, rate numerator `r`, zero numerator
`l` and common rate numerator `g`. The integer division is zero at `r = 0`. -/
def split (D r l g : ℕ) : Label → ℕ
  | none => D - r
  | some (true, false) => g*l/r
  | some (true, true) => g - g*l/r
  | some (false, false) => l - g*l/r
  | some (false, true) => r - l - (g - g*l/r)

theorem split_valid {r l g : ℕ} (hl : l ≤ r) (hg : g ≤ r) :
    g*l/r ≤ g ∧ g*l/r ≤ l ∧ g - g*l/r ≤ r - l := by
  have h₁ : g*l/r ≤ g :=
    Nat.div_le_of_le_mul ((Nat.mul_le_mul_left _ hl).trans_eq (Nat.mul_comm _ _))
  have h₂ : g*l/r ≤ l := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hg)
  refine ⟨h₁, h₂, ?_⟩
  by_cases ht : g + l ≤ r
  · exact (Nat.sub_le _ _).trans (Nat.le_sub_of_add_le ht)
  have hr : 0 < r := by omega
  have h₃ : g+l-r ≤ g*l/r := by
    apply (Nat.le_div_iff_mul_le hr).mpr
    rw [Nat.sub_mul]
    apply Nat.sub_le_iff_le_add.mpr
    have hprod : 0 ≤ ((r:ℤ) - g) * ((r:ℤ) - l) :=
      mul_nonneg (by omega) (by omega)
    zify
    nlinarith
  omega

/-- Exact common count, exact zero count, exact one count and exact sum. -/
theorem split_totals {D r l g : ℕ} (hr : r ≤ D) (hl : l ≤ r) (hg : g ≤ r) :
    (∑ b, split D r l g (some (true,b))) = g ∧
    (∑ c, split D r l g (some (c,false))) = l ∧
    (∑ c, split D r l g (some (c,true))) = r-l ∧
    (∑ t, split D r l g t) = D := by
  obtain ⟨h₁, h₂, h₃⟩ := split_valid hl hg
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, split]
  omega

variable {I : Type} [Fintype I] [Nonempty I]

/-- A rounded local rate, in word units. -/
def localCount (b : ℕ) (hi lo : I → ℤ) (i : I) : ℕ :=
  2^b - clip (2^b) (hi i) + clip (2^b) (lo i)

/-- Common discard count, computed by a finite minimum. -/
def commonCount (b : ℕ) (hi lo : I → ℤ) : ℕ :=
  univ.inf' univ_nonempty (localCount b hi lo)

/-- A concrete word table accepted directly by `LabelWords.sample`. -/
def counts (b : ℕ) (hi lo : I → ℤ) (i : I) : Label → ℕ :=
  split (2^b) (localCount b hi lo i) (clip (2^b) (lo i)) (commonCount b hi lo)

theorem count_bounds (b : ℕ) (hi lo : I → ℤ) (hord : ∀ i, lo i ≤ hi i) (i : I) :
    localCount b hi lo i ≤ 2^b ∧
    clip (2^b) (lo i) ≤ localCount b hi lo i ∧
    commonCount b hi lo ≤ localCount b hi lo i := by
  refine ⟨?_, Nat.le_add_left _ _, Finset.inf'_le _ (mem_univ i)⟩
  have h := clip_mono (2^b) (hord i)
  have h' := clip_le (2^b) (hi i)
  unfold localCount
  omega

theorem counts_sum (b : ℕ) (hi lo : I → ℤ) (hord : ∀ i, lo i ≤ hi i) (i : I) :
    ∑ t, counts b hi lo i t = 2^b := by
  obtain ⟨hr, hl, hg⟩ := count_bounds b hi lo hord i
  exact (split_totals hr hl hg).2.2.2

theorem clip_error {D : ℕ} (hD : 0 < D) {z : ℤ} {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (he : |(z:ℝ) / D - x| ≤ 8 / D) :
    |(D:ℝ) * x - clip D z| ≤ 8 := by
  have hDp : (0:ℝ) < D := by exact_mod_cast hD
  have hdx : 0 ≤ (D:ℝ) * x := mul_nonneg hDp.le hx.1
  have hdx' : (D:ℝ) * x ≤ D := mul_le_of_le_one_right hDp.le hx.2
  have heb : |(z:ℝ) - D*x| ≤ 8 := by
    have h := mul_le_mul_of_nonneg_left he hDp.le
    rw [← abs_of_pos hDp, ← abs_mul, abs_of_pos hDp, mul_div_cancel₀ _ hDp.ne',
      mul_sub, mul_div_cancel₀ _ hDp.ne'] at h
    exact h
  rcases le_total z 0 with hz | hz
  · have hz' : (z:ℝ) ≤ 0 := by exact_mod_cast hz
    simp only [clip, Int.toNat_of_nonpos hz, Nat.zero_min, Nat.cast_zero]
    exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp heb).1]⟩
  have hz' : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz
  rcases le_total z.toNat D with ht | ht
  · rw [clip, min_eq_left ht, hz', abs_sub_comm]
    exact heb
  · rw [clip, min_eq_right ht]
    have ht' : (D:ℝ) ≤ z.toNat := by exact_mod_cast ht
    exact abs_le.mpr ⟨by linarith [(abs_le.mp heb).2], by linarith⟩

/-- A finite minimum is stable at the same uniform additive accuracy. -/
theorem min_error {r : I → ℕ} {γ : I → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (he : ∀ i, |D * γ i - r i| ≤ 16) :
    |D * univ.inf' univ_nonempty γ - (univ.inf' univ_nonempty r : ℕ)| ≤ 16 := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty γ
  obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' univ_nonempty r
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h : ((univ.inf' univ_nonempty r : ℕ) : ℝ) ≤ r i := by
      exact_mod_cast inf'_le r (mem_univ i)
    rw [hi]
    linarith [(abs_le.mp (he i)).1]
  · have h := mul_le_mul_of_nonneg_left (inf'_le γ (mem_univ j)) hD
    rw [hj]
    linarith [(abs_le.mp (he j)).2]

/-- The floor is stable on the scale of the common rate. This avoids any
assumption that the denominator of the bias is bounded away from zero. -/
theorem common_zero_error {r l g : ℕ} (hg : g ≤ r) {q : ℝ}
    (he : |(r:ℝ) * q - l| ≤ 24) :
    |(g:ℝ) * q - ((g*l/r : ℕ) : ℝ)| ≤ 25 := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have hg0 := Nat.eq_zero_of_le_zero (hg.trans_eq hr)
    simp [hg0]
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hg' : (g:ℝ) ≤ r := by exact_mod_cast hg
  have hd : ((g*l/r : ℕ) : ℝ) * r ≤ (g:ℝ) * l := by
    exact_mod_cast Nat.div_mul_le_self (g*l) r
  have hu : (g:ℝ) * l < ((g*l/r : ℕ) : ℝ) * r + r := by
    exact_mod_cast Nat.lt_div_mul_add (a := g*l) hr
  have hz : (0:ℝ) ≤ g := by positivity
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hz
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hz
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ hr' <;> nlinarith

/-- Error budget in units of one word, before normalization by `D`. -/
theorem split_errors {D r l g : ℕ} (hr : r ≤ D) (hl : l ≤ r) (hg : g ≤ r)
    {γ g₀ q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (her : |(D:ℝ) * γ - r| ≤ 16)
    (hel : |(D:ℝ) * γ * q - l| ≤ 8)
    (heg : |(D:ℝ) * g₀ - g| ≤ 16) :
    (∑ t, |(D:ℝ) * labelWeight g₀ γ q t - (split D r l g t : ℝ)|) ≤ 244 := by
  have hmul : ∀ {x y : ℝ}, |x-y| ≤ 16 → |x*q - y*q| ≤ 16 := by
    intro x y h
    rw [← sub_mul, abs_mul, abs_of_nonneg hq.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq.2).trans h
  have he : |(r:ℝ) * q - l| ≤ 24 := by
    rw [abs_sub_comm] at her
    exact (abs_sub_le _ ((D:ℝ)*γ*q) _).trans
      ((add_le_add (hmul her) hel).trans_eq (by norm_num))
  have hc : |(D:ℝ) * g₀ * q - ((g*l/r : ℕ) : ℝ)| ≤ 41 :=
    (abs_sub_le _ ((g:ℝ)*q) _).trans
      ((add_le_add (hmul heg) (common_zero_error hg he)).trans_eq (by norm_num))
  obtain ⟨hc₁, hc₂, hc₃⟩ := split_valid hl hg
  have hkeep : |(D:ℝ) * (1 - γ) - ((D-r : ℕ):ℝ)| ≤ 16 := by
    rw [Nat.cast_sub hr, mul_sub, mul_one, sub_sub_sub_cancel_left, abs_sub_comm]
    exact her
  have hcommon : |(D:ℝ) * (g₀ * (1-q)) - ((g - g*l/r : ℕ):ℝ)| ≤ 57 := by
    rw [Nat.cast_sub hc₁]
    rcases abs_le.mp hc with ⟨h₁, h₂⟩
    rcases abs_le.mp heg with ⟨h₃, h₄⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hextra₀ : |(D:ℝ) * ((γ-g₀)*q) - ((l - g*l/r : ℕ):ℝ)| ≤ 49 := by
    rw [Nat.cast_sub hc₂]
    rcases abs_le.mp hc with ⟨h₁, h₂⟩
    rcases abs_le.mp hel with ⟨h₃, h₄⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hextra₁ : |(D:ℝ) * ((γ-g₀)*(1-q)) - ((r - l - (g - g*l/r) : ℕ):ℝ)| ≤ 81 := by
    rw [Nat.cast_sub hc₃, Nat.cast_sub hl]
    rcases abs_le.mp hcommon with ⟨h₁, h₂⟩
    rcases abs_le.mp hel with ⟨h₃, h₄⟩
    rcases abs_le.mp her with ⟨h₅, h₆⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, Heterogeneous.labelWeight,
    bit, Bool.false_eq_true, ↓reduceIte, split]
  rw [← mul_assoc (D:ℝ) g₀ q]
  linarith only [hkeep, hcommon, hc, hextra₀, hextra₁]

theorem word_tv_le {D : ℝ} (hD : 0 < D) (p : Label → ℝ) (c : Label → ℕ)
    (he : (∑ t, |D * p t - (c t : ℝ)|) ≤ 244) :
    tv p (fun t => (c t : ℝ) / D) ≤ 122 / D := by
  rw [tv, le_div_iff₀ hD, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    Finset.sum_mul]
  refine (le_of_eq (sum_congr rfl fun t _ => ?_)).trans (he.trans_eq (by norm_num))
  rw [← abs_of_pos hD, ← abs_mul, abs_of_pos hD, sub_mul, div_mul_cancel₀ _ hD.ne',
    mul_comm]

omit [Fintype I] [Nonempty I] in
theorem spectrum_errors (N : I → QubitChannel) (b : ℕ) (hi lo : I → ℤ)
    (hhi : ∀ i, |(hi i:ℝ) / 2^b - lamHi (N i)| ≤ 8 / 2^b)
    (hlo : ∀ i, |(lo i:ℝ) / 2^b - lamLo (N i)| ≤ 8 / 2^b) (i : I) :
    |((2^b:ℕ):ℝ) * gammaEff (N i) - localCount b hi lo i| ≤ 16 ∧
    |((2^b:ℕ):ℝ) * gammaEff (N i) * fillBias (N i) - clip (2^b) (lo i)| ≤ 8 := by
  obtain ⟨hl, hle, hh⟩ := lam_bounds (N i)
  have hd : 0 < (2^b:ℕ) := by positivity
  have hL := clip_error hd (z := lo i) ⟨hl, hle.trans hh⟩ (by simpa using hlo i)
  have hH := clip_error hd (z := hi i) ⟨hl.trans hle, hh⟩ (by simpa using hhi i)
  constructor
  · unfold localCount gammaEff rate
    rw [Nat.cast_add, Nat.cast_sub (clip_le _ _)]
    obtain ⟨h₁, h₂⟩ := abs_le.mp hL
    obtain ⟨h₃, h₄⟩ := abs_le.mp hH
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hq : gammaEff (N i) * fillBias (N i) = lamLo (N i) :=
      (rate_bounds hl hle hh).2.2.2.2
    rw [mul_assoc, hq]
    exact hL

/-- The local TV budget, with the explicit constant from the integer sum. -/
theorem counts_tv_strong (N : I → QubitChannel) (b : ℕ) (hi lo : I → ℤ)
    (hord : ∀ i, lo i ≤ hi i)
    (hhi : ∀ i, |(hi i:ℝ) / 2^b - lamHi (N i)| ≤ 8 / 2^b)
    (hlo : ∀ i, |(lo i:ℝ) / 2^b - lamLo (N i)| ≤ 8 / 2^b) (i : I) :
    tv (Heterogeneous.labelWeight (univ.inf' univ_nonempty (fun j => gammaEff (N j)))
      (gammaEff (N i)) (fillBias (N i))) (LabelWords.weight b (counts b hi lo) i) ≤
      122 / 2^b := by
  obtain ⟨hl, hle, hh⟩ := lam_bounds (N i)
  obtain ⟨hr, hL, hg⟩ := count_bounds b hi lo hord i
  have hq : fillBias (N i) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(rate_bounds hl hle hh).2.2.1, (rate_bounds hl hle hh).2.2.2.1⟩
  have he := spectrum_errors N b hi lo hhi hlo
  have hmin := min_error (r := localCount b hi lo) (γ := fun j => gammaEff (N j))
    (D := ((2^b:ℕ):ℝ)) (by positivity) (fun j => (he j).1)
  have hs := split_errors hr hL hg hq (he i).1 (he i).2 hmin
  apply word_tv_le (by positivity : (0:ℝ) < 2^b) _ (counts b hi lo i)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs

/-- SM S7 label budget, with a power-of-two constant for the precision choice. -/
theorem counts_tv (N : I → QubitChannel) (b : ℕ) (hi lo : I → ℤ)
    (hord : ∀ i, lo i ≤ hi i)
    (hhi : ∀ i, |(hi i:ℝ) / 2^b - lamHi (N i)| ≤ 8 / 2^b)
    (hlo : ∀ i, |(lo i:ℝ) / 2^b - lamLo (N i)| ≤ 8 / 2^b) (i : I) :
    tv (Heterogeneous.labelWeight (univ.inf' univ_nonempty (fun j => gammaEff (N j)))
      (gammaEff (N i)) (fillBias (N i))) (LabelWords.weight b (counts b hi lo) i) ≤
      256 / 2^b :=
  (counts_tv_strong N b hi lo hord hhi hlo i).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end Paper.LabelCounts
