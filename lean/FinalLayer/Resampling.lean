import FinalLayer.Decay
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The resampling proof in Lemma 5. Two processes model the path from
a large value to equilibrium and the path between independent endpoints. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

open MeasureTheory

def small (t x : ℝ) : ℝ := if |x| < t then 1 else 0
def positiveFlag (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
def deficit (x z : ℝ) : ℝ := |x| - (2 * positiveFlag z - 1) * x

theorem first_drop {δ : ℝ} (hδ : 0 ≤ δ) (u : ℕ → ℝ) (hu : 1 ≤ |u 0|) (m : ℕ) :
    small (δ^m) (u m) ≤ ∑ i ∈ range m, small (δ*|u i|) (u (i+1)) := by
  induction m with
  | zero => simp [small, not_lt.mpr hu]
  | succ m ih =>
    rw [sum_range_succ]
    apply le_trans _ (add_le_add ih (le_refl _))
    rw [pow_succ']
    by_cases h : |u m| < δ^m
    · simp only [small, if_pos h]
      split_ifs <;> norm_num
    have ht := mul_le_mul_of_nonneg_left (le_of_not_gt h) hδ
    simp only [small, if_neg h]
    split_ifs <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

theorem small_ball {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (u : ℕ → Ω → ℝ)
    (start : ∀ ω, 1 ≤ |u 0 ω|)
    (last : Integrable (fun ω => small (δ^m) (u m ω)) ν)
    (step : ∀ i < m, Integrable (fun ω => small (δ*|u i ω|) (u (i+1) ω)) ν)
    (drop : ∀ i < m, (∫ ω, small (δ*|u i ω|) (u (i+1) ω) ∂ν) ≤ 4*δ) :
    (∫ ω, small (δ^m) (u m ω) ∂ν) ≤ 4*m*δ := by
  let f := fun i ω => small (δ*|u i ω|) (u (i+1) ω)
  have hf : ∀ i ∈ range m, Integrable (f i) ν :=
    fun i hi => step i (mem_range.mp hi)
  have h := integral_mono last (integrable_finset_sum _ hf)
    (fun ω => first_drop hδ (fun i => u i ω) (start ω) m)
  rw [integral_finset_sum _ hf] at h
  apply h.trans
  apply (sum_le_sum (s := range m) (fun i hi => drop i (mem_range.mp hi))).trans
  rw [sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem sign_balance [IsProbabilityMeasure ν] {A r : ℝ} (hA : 0 < A)
    (f : Ω → ℝ) (hi : Integrable f ν)
    (hq : Integrable (fun ω => positiveFlag (f ω)) ν)
    (hbound : ∀ ω, |f ω| ≤ A)
    (habs : (∫ ω, |f ω| ∂ν) = 1) (hmean : |∫ ω, f ω ∂ν| ≤ r) :
    let q := ∫ ω, positiveFlag (f ω) ∂ν
    (1-r)/(2*A) ≤ 2*q*(1-q) := by
  have hp := integral_mono (hi.abs.add hi) (hq.const_mul (2*A))
    (show ∀ ω, |f ω| + f ω ≤ 2*A * positiveFlag (f ω) from by
      intro ω
      have ha := hbound ω
      by_cases h : 0 ≤ f ω
      · simp [positiveFlag, h]; linarith [le_abs_self (f ω)]
      · simp [positiveFlag, h, abs_of_neg (lt_of_not_ge h)])
  have hn := integral_mono (hi.abs.sub hi)
    (((integrable_const (μ := ν) (1:ℝ)).sub hq).const_mul (2*A))
    (show ∀ ω, |f ω| - f ω ≤ 2*A * (1-positiveFlag (f ω)) from by
      intro ω
      have ha := hbound ω
      by_cases h : 0 ≤ f ω
      · simp [positiveFlag, h, abs_of_nonneg h]
      · simp [positiveFlag, h]; linarith [neg_le_abs (f ω)])
  simp only [Pi.add_apply, Pi.sub_apply] at hp hn
  rw [integral_add hi.abs hi, habs, integral_const_mul] at hp
  rw [integral_sub hi.abs hi, habs, integral_const_mul,
    integral_sub (integrable_const _) hq, integral_const] at hn
  simp at hn
  obtain ⟨hl, hr⟩ := abs_le.mp hmean
  let q := ∫ ω, positiveFlag (f ω) ∂ν
  have hp' : (1-r)/(2*A) ≤ q := by
    rw [div_le_iff₀ (by positivity)]
    dsimp [q]; linarith
  have hn' : (1-r)/(2*A) ≤ 1-q := by
    rw [div_le_iff₀ (by positivity)]
    dsimp [q]; linarith
  change _ ≤ 2*q*(1-q)
  by_cases h : q ≤ 1/2
  · have hq0 : 0 ≤ q := integral_nonneg (fun ω => by unfold positiveFlag; split <;> norm_num)
    nlinarith
  · have hq1 : q ≤ 1 := by
      have hh := integral_mono hq (integrable_const (1:ℝ))
        (fun ω => by unfold positiveFlag; split <;> norm_num)
      simpa [q] using hh
    nlinarith

theorem mismatch (t x z : ℝ) :
    2*t*|positiveFlag x - positiveFlag z| ≤ deficit x z + 2*t*small t x := by
  unfold deficit positiveFlag small
  by_cases hx : 0 ≤ x
  · simp only [if_pos hx, abs_of_nonneg hx]
    split_ifs <;> norm_num <;> linarith
  · simp only [if_neg hx, abs_of_neg (lt_of_not_ge hx)]
    split_ifs <;> norm_num <;> linarith

def penalty (t x z : ℝ) : ℝ := deficit x z + 2*t*small t x

theorem path_loss {t : ℝ} (ht : 0 ≤ t) (g z : ℕ → ℝ) (m : ℕ) :
    2*t * |positiveFlag (g m) - positiveFlag (g 0)| ≤
      ∑ j ∈ range m, (penalty t (g j) (z j) + penalty t (g (j+1)) (z j)) := by
  let f := fun i => positiveFlag (g i)
  have h := abs_sum_le_sum_abs (fun i => f (i+1) - f i) (range m)
  rw [sum_range_sub f] at h
  have h2 : 0 ≤ 2*t := by positivity
  apply (mul_le_mul_of_nonneg_left h h2).trans
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [abs_sub_comm]
  have hstep := abs_sub_le (f j) (positiveFlag (z j)) (f (j+1))
  rw [abs_sub_comm (positiveFlag (z j))] at hstep
  apply (mul_le_mul_of_nonneg_left hstep h2).trans
  rw [mul_add]
  exact add_le_add (mismatch t (g j) (z j)) (mismatch t (g (j+1)) (z j))

structure SliceInput (ν : Measure Ω) (t b L : ℝ) (f z : Ω → ℝ) : Prop where
  integrableLoss : Integrable (fun ω => deficit (f ω) (z ω)) ν
  meanLoss : (∫ ω, deficit (f ω) (z ω) ∂ν) = 1-L
  integrableSmall : Integrable (fun ω => small t (f ω)) ν
  nearZero : (∫ ω, small t (f ω) ∂ν) ≤ b

theorem penalty_bound {t b L : ℝ} (ht : 0 ≤ t) {f z : Ω → ℝ}
    (H : SliceInput ν t b L f z) :
    Integrable (fun ω => penalty t (f ω) (z ω)) ν ∧
    (∫ ω, penalty t (f ω) (z ω) ∂ν) ≤ 1-L + 2*t*b := by
  have h := H.integrableSmall.const_mul (2*t)
  refine ⟨H.integrableLoss.add h, ?_⟩
  unfold penalty
  rw [integral_add H.integrableLoss h, H.meanLoss, integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left H.nearZero (by positivity))

theorem resampling_gap {m : ℕ} {p t b : ℝ} (ht : 0 < t)
    (g z : ℕ → Ω → ℝ) (L : ℕ → ℝ)
    (hends : Integrable (fun ω => |positiveFlag (g m ω) - positiveFlag (g 0 ω)|) ν)
    (hflip : p ≤ ∫ ω, |positiveFlag (g m ω) - positiveFlag (g 0 ω)| ∂ν)
    (hs : ∀ j < m, SliceInput ν t b (L j) (g j) (z j))
    (hs' : ∀ j < m, SliceInput ν t b (L j) (g (j+1)) (z j))
    (hb : 4*m*b ≤ p) :
    (∑ j ∈ range m, L j) ≤ (m:ℝ) - t*p/2 := by
  let f := fun j ω => penalty t (g j ω) (z j ω) + penalty t (g (j+1) ω) (z j ω)
  have hf : ∀ j ∈ range m, Integrable (f j) ν := by
    intro j hj
    have h := mem_range.mp hj
    exact (penalty_bound ht.le (hs j h)).1.add (penalty_bound ht.le (hs' j h)).1
  have hu : ∀ j ∈ range m, (∫ ω, f j ω ∂ν) ≤ (2 + 4*t*b) - 2*L j := by
    intro j hj
    have h := mem_range.mp hj
    obtain ⟨hi, hv⟩ := penalty_bound ht.le (hs j h)
    obtain ⟨hi', hv'⟩ := penalty_bound ht.le (hs' j h)
    dsimp only [f]
    rw [integral_add hi hi']
    linarith
  have h := integral_mono (hends.const_mul (2*t)) (integrable_finset_sum _ hf)
    (fun ω => path_loss ht.le (fun i => g i ω) (fun i => z i ω) m)
  rw [integral_const_mul, integral_finset_sum _ hf] at h
  have hsum := (mul_le_mul_of_nonneg_left hflip (by positivity : 0 ≤ 2*t)).trans
    (h.trans (sum_le_sum hu))
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  linarith [mul_le_mul_of_nonneg_left hb ht.le]

theorem slice_drop {δ u s prob : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hu : 0 ≤ u)
    (H : prob = 0 ∨ (0 < s ∧ (1-δ)*u ≤ 2*s ∧ prob ≤ δ*u/s)) :
    prob ≤ 4*δ := by
  rcases H with rfl | ⟨hs, h, hprob⟩
  · positivity
  have hx : u ≤ 4*s := by nlinarith
  apply hprob.trans
  rw [div_le_iff₀ hs]
  nlinarith

theorem coordinate_average [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {A r η : ℝ} (hA : 0 < A) (hr : 0 < r) (hr' : r < 1) (hη : 0 ≤ η)
    (g z : ℕ → Ω → ℝ) (L : ℕ → ℝ)
    (hi : Integrable (g 0) ν) (hq : Integrable (fun ω => positiveFlag (g 0 ω)) ν)
    (hbound : ∀ ω, |g 0 ω| ≤ A) (habs : (∫ ω, |g 0 ω| ∂ν) = 1)
    (hends : Integrable (fun ω => |positiveFlag (g m ω) - positiveFlag (g 0 ω)|) ν)
    (hind : let q := ∫ ω, positiveFlag (g 0 ω) ∂ν
            (∫ ω, |positiveFlag (g m ω) - positiveFlag (g 0 ω)| ∂ν) = 2*q*(1-q))
    (hcontract : ∀ j < m, L j ≤ 1) :
    let p := (1-r)/(2*A)
    let δ := p/(16*(m:ℝ)^2)
    let t := δ^m
    η ≤ t*p/(2*m) →
    (∀ j < m, SliceInput ν t (4*m*δ) (L j) (g j) (z j)) →
    (∀ j < m, SliceInput ν t (4*m*δ) (L j) (g (j+1)) (z j)) →
    (∑ j ∈ range m, L j) / (m:ℝ) ≤ 1-η + η/r * |∫ ω, g 0 ω ∂ν| := by
  intro p δ t hη' hs hs'
  have hm' : 0 < (m:ℝ) := by positivity
  have hp : 0 < p := div_pos (sub_pos.mpr hr') (by positivity)
  have ht : 0 < t := by unfold t δ; positivity
  rw [div_le_iff₀ hm']
  rcases le_total r |∫ ω, g 0 ω ∂ν| with hlarge | hsmall
  · have hsum := sum_le_sum (s := range m) (fun j hj => hcontract j (mem_range.mp hj))
    rw [sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
    have hx := mul_le_mul_of_nonneg_left hlarge (div_nonneg hη hr.le)
    rw [div_mul_cancel₀ _ hr.ne'] at hx
    exact hsum.trans (le_mul_of_one_le_left hm'.le (by linarith))
  have he : p ≤ ∫ ω, |positiveFlag (g m ω) - positiveFlag (g 0 ω)| ∂ν := by
    dsimp only at hind
    rw [hind]
    exact sign_balance hA _ hi hq hbound habs hsmall
  have hb : 4*m*(4*m*δ) ≤ p := by
    unfold δ
    exact le_of_eq (by field_simp; ring)
  have hgap := resampling_gap ht g z L hends he hs hs' hb
  rw [le_div_iff₀ (by positivity)] at hη'
  have hn : 0 ≤ η/r * |∫ ω, g 0 ω ∂ν| * m := by positivity
  linarith

end
end FinalLayer
