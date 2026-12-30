import Paper.LabelCounts
import Paper.LabelWords
import Paper.FinitePrecision

/-!
# Word bounds and total label error (SM S7)

Accuracy relative to a physical eigenvalue gives a uniform input width.
The numerator of the integer division is the only quadratic magnitude
that has to be represented. The label TV is summed before postprocessing.
-/

set_option autoImplicit false
namespace Paper.LabelCounts
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.LabelWords
open Paper.Heterogeneous Paper.FinitePrecision

/-- The signed inputs fit in a magnitude word with four spare bits,
including the case b = 0. -/
theorem numerator_bound {b : ℕ} {z : ℤ} {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (he : |(z:ℝ) / 2^b - x| ≤ 8 / 2^b) : z.natAbs < 2^(b+4) := by
  have hp : (0:ℝ) < 2^b := by positivity
  have h : |(z:ℝ) - 2^b*x| ≤ 8 := by
    have ht := mul_le_mul_of_nonneg_left he hp.le
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_div_cancel₀ _ hp.ne',
      mul_sub, mul_div_cancel₀ _ hp.ne'] at ht
    exact ht
  have hl : 0 ≤ (2:ℝ)^b * x := mul_nonneg hp.le hx.1
  have hu : (2:ℝ)^b * x ≤ 2^b := mul_le_of_le_one_right hp.le hx.2
  have h1 : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have hz : |(z:ℝ)| < 2^(b+4) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rw [pow_add, abs_lt]
    constructor <;> linarith
  have hz' : |z| < (2:ℤ)^(b+4) := by exact_mod_cast hz
  exact_mod_cast (show (z.natAbs:ℤ) < 2^(b+4) by simpa using hz')

variable {I : Type} [Fintype I] [Nonempty I]

theorem counts_bound (b : ℕ) (hi lo : I → ℤ) (hord : ∀ i, lo i ≤ hi i)
    (i : I) (l : Label) : counts b hi lo i l ≤ 2^b :=
  (single_le_sum (f := counts b hi lo i) (fun _ _ => Nat.zero_le _)
    (mem_univ l)).trans_eq (counts_sum b hi lo hord i)

theorem division_bounds (b : ℕ) (hi lo : I → ℤ) (hord : ∀ i, lo i ≤ hi i) (i : I) :
    commonCount b hi lo * clip (2^b) (lo i) ≤ 2^(2*b) ∧
    localCount b hi lo i ≤ 2^b ∧
    commonCount b hi lo * clip (2^b) (lo i) / localCount b hi lo i ≤ 2^b := by
  obtain ⟨hr, hl, hg⟩ := count_bounds b hi lo hord i
  refine ⟨?_, hr, (split_valid hl hg).1.trans (hg.trans hr)⟩
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (hg.trans hr) (hl.trans hr)

/-- Sum the local label errors for an arbitrary finite nonempty set of sites. -/
theorem counts_sum_tv (N : I → QubitChannel) (b : ℕ) (hi lo : I → ℤ)
    (hord : ∀ i, lo i ≤ hi i)
    (hhi : ∀ i, |(hi i:ℝ) / 2^b - lamHi (N i)| ≤ 8 / 2^b)
    (hlo : ∀ i, |(lo i:ℝ) / 2^b - lamLo (N i)| ≤ 8 / 2^b) :
    (∑ i, tv (Heterogeneous.labelWeight (univ.inf' univ_nonempty (fun j => gammaEff (N j)))
      (gammaEff (N i)) (fillBias (N i))) (LabelWords.weight b (counts b hi lo) i)) ≤
      Fintype.card I * (122 / (2:ℝ)^b) := by
  refine (sum_le_sum (s := univ) fun i _ =>
    counts_tv_strong N b hi lo hord hhi hlo i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- Nine additional word bits suffice for the label budget ε/16. -/
theorem label_precision {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) {b : ℕ}
    (hb : coinBits n ε + 9 ≤ b) :
    (n:ℝ) * (122 / (2:ℝ)^b) ≤ ε / 16 := by
  have h := dyadic_budget hn hε
  dsimp only at h
  rw [pow_add, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (2:ℝ)^n ≠ 0)] at h
  have hp : (2:ℝ)^(coinBits n ε + 9) ≤ 2^b := pow_le_pow_right₀ (by norm_num) hb
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 122) (by positivity) hp) (by positivity : (0:ℝ) ≤ n)).trans ?_
  rw [pow_add, ← div_div]
  rw [show (122:ℝ) / 2^coinBits n ε = 122 * (1 / 2^coinBits n ε) by ring]
  norm_num at h ⊢
  linarith

/-- With all site counts computed as above, replacing the ideal independent
labels by their integer decoder costs at most ε/16. Retained histories use
the same arbitrary second-word algorithm on both sides. -/
theorem implemented_label_tv {L b : ℕ} [Nonempty (Site L)]
    (N : Site L → QubitChannel) (hi lo : Site L → ℤ)
    (hord : ∀ i, lo i ≤ hi i)
    (hhi : ∀ i, |(hi i:ℝ) / 2^b - lamHi (N i)| ≤ 8 / 2^b)
    (hlo : ∀ i, |(lo i:ℝ) / 2^b - lamLo (N i)| ≤ 8 / 2^b)
    {ε : ℝ} (hε : 0 < ε) (hb : coinBits (L*L) ε + 9 ≤ b)
    (run : Run L b) :
    tv (maskedLaw (univ.inf' univ_nonempty (fun j => gammaEff (N j)))
      (fun i => gammaEff (N i)) (fun i => fillBias (N i)) (retainedLaw run))
      (law (counts b hi lo) run) ≤ ε / 16 := by
  have hγ (i : Site L) := rate_bounds (lam_bounds (N i)).1 (lam_bounds (N i)).2.1
    (lam_bounds (N i)).2.2
  refine (LabelWords.tv_le _ (counts_sum b hi lo hord) run
    (le_inf' _ _ fun i _ => (hγ i).1)
    (fun i => inf'_le _ (mem_univ i))
    (fun i => (hγ i).2.1)
    (fun i => ⟨(hγ i).2.2.1, (hγ i).2.2.2.1⟩)).trans ?_
  refine (counts_sum_tv N b hi lo hord hhi hlo).trans ?_
  have hcard : Fintype.card (Site L) = L * L := by simp [Site]
  rw [hcard]
  exact label_precision (hcard ▸ Fintype.card_pos) hε hb

end Paper.LabelCounts
