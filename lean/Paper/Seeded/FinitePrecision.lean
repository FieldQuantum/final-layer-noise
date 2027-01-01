import Paper.Seeded.AdaptiveWindow
import Mathlib.MeasureTheory.Function.Floor

/-! SM, cost and precision. The comparison is with the exact-history prefix, never
with prefixes drawn from the inexact sampler. In particular no positive lower bound
on the probability of a conditioning record is needed. -/
set_option autoImplicit false
namespace Paper.Seeded.FinitePrecision
open Finset Real MeasureTheory FinalLayer
open Paper.HaarMeasure Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.MainTheorems Paper.Seeded.AdaptiveWindow
noncomputable section

abbrev Gates (L d : ℕ) := Fin (circuitEdges L d).length → Gate EdgeSpace

/-- Dyadic truncation of a nonnegative number. -/
def down (b : ℕ) (x : ℝ) : ℝ := (⌊x * 2 ^ b⌋₊ : ℝ) / 2 ^ b

theorem down_bounds (b : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ down b x ∧ down b x ≤ x ∧ |x - down b x| ≤ 1 / 2 ^ b := by
  have h : (0 : ℝ) < 2 ^ b := by positivity
  have hu : down b x ≤ x := (div_le_iff₀ h).mpr (Nat.floor_le (mul_nonneg hx h.le))
  refine ⟨by unfold down; positivity, hu, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hu), sub_le_iff_le_add, down, ← add_div,
      le_div_iff₀ h, add_comm]
  exact (Nat.lt_floor_add_one _).le

/-- Clip possibly negative entries before normalization. Use a fair coin at zero mass. -/
def normalize (u v : ℝ) : ℝ :=
  if max 0 u + max 0 v = 0 then 1 / 2 else max 0 u / (max 0 u + max 0 v)

theorem normalize_spec (u v : ℝ) :
    0 ≤ normalize u v ∧ normalize u v ≤ 1 ∧
      (max 0 u + max 0 v) * normalize u v = max 0 u := by
  have hu := le_max_left (0 : ℝ) u
  have hv := le_max_left (0 : ℝ) v
  unfold normalize
  split
  · rename_i h; constructor <;> [norm_num; constructor <;> linarith]
  · rename_i h
    have hs := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm h)
    exact ⟨div_nonneg hu hs.le, (div_le_one hs).mpr (by linarith), mul_div_cancel₀ _ h⟩

/-- Two independent additive errors in joint masses and a final b-bit coin.
No assumption on the signs of the two estimates or on either denominator. -/
theorem weighted_rounding {a c u v r ξ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hr : (a + c) * r = a) (hu : |a - u| ≤ ξ) (hv : |c - v| ≤ ξ) (b : ℕ) :
    (a + c) * |r - down b (normalize u v)| ≤ ξ + (a + c) * (1 / 2 ^ b) := by
  obtain ⟨h₀, h₁, hq⟩ := normalize_spec u v
  have he := transition_precision ha hc hu hv hr hq h₀ h₁
  have ht : tv (bit r) (bit (normalize u v)) = |r - normalize u v| := by
    rw [tv_bit, show 2*r-1-(2*normalize u v-1) = 2*(r-normalize u v) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [ht] at he
  apply (mul_le_mul_of_nonneg_left (abs_sub_le r (normalize u v) _) (add_nonneg ha hc)).trans
  rw [mul_add]
  exact add_le_add he (mul_le_mul_of_nonneg_left (down_bounds b h₀).2.2 (add_nonneg ha hc))

variable {L : ℕ}

/-- Joint probability, as a sum of Born probabilities over a cylinder. -/
def joint (p : (Site L → Bool) → ℝ) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) : ℝ :=
  ∑ y ∈ univ.filter (fun y => agreeOn A x y ∧ y i = s), p y

theorem joint_split (p : (Site L → Bool) → ℝ) (A : Finset (Site L))
    (i : Site L) (x : Site L → Bool) :
    joint p A i x false + joint p A i x true = marginalOn p A x := by
  unfold joint marginalOn
  rw [← sum_union]
  · apply sum_congr _ fun _ _ => rfl
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union]
    cases y i <;> simp
  · rw [disjoint_left]
    intro y h₀ h₁
    exact Bool.false_ne_true ((mem_filter.mp h₀).2.2.symm.trans (mem_filter.mp h₁).2.2)

lemma joint_congr {A : Finset (Site L)} {x y : Site L → Bool} (h : agreeOn A x y)
    (p : (Site L → Bool) → ℝ) (i : Site L) (s : Bool) : joint p A i x s = joint p A i y s := by
  apply sum_congr _ fun _ _ => rfl
  ext z
  have he : agreeOn A x z ↔ agreeOn A y z :=
    ⟨fun g v hv => (g v hv).trans (h v hv).symm, fun g v hv => (g v hv).trans (h v hv)⟩
  simp only [mem_filter, he]

/-- Round the two joint probabilities to m fractional bits, normalize, and
truncate the resulting probability of false to b bits. -/
def dyadic (p : (Site L → Bool) → ℝ) (m b : ℕ) : WindowRule L where
  prob A i x := down b (normalize (down m (joint p A i x false)) (down m (joint p A i x true)))
  bounds A i x := by
    have hs := normalize_spec (down m (joint p A i x false)) (down m (joint p A i x true))
    have h := down_bounds b hs.1
    exact ⟨h.1, h.2.1.trans hs.2.1⟩
  congr := by
    intro A i x y h
    rw [joint_congr h p i false, joint_congr h p i true]

variable {p : (Site L → Bool) → ℝ}

def LocalAccuracy (p : (Site L → Bool) → ℝ) (q : WindowRule L) (m b : ℕ) : Prop :=
  ∀ A i x, marginalOn p A x * |condFalseOn p A i x - q.prob A i x| ≤
    1 / 2 ^ m + marginalOn p A x * (1 / 2 ^ b)

theorem local_of_joint (hp : ∀ x, 0 ≤ p x) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (m b : ℕ) (u : Bool → ℝ)
    (hu : ∀ s, |joint p A i x s - u s| ≤ 1 / 2 ^ m) :
    marginalOn p A x * |condFalseOn p A i x - down b (normalize (u false) (u true))| ≤
      1 / 2 ^ m + marginalOn p A x * (1 / 2 ^ b) := by
  have hj (s : Bool) : 0 ≤ joint p A i x s := sum_nonneg fun y _ => hp y
  have hr : (joint p A i x false + joint p A i x true) * condFalseOn p A i x =
      joint p A i x false := by
    rw [joint_split]
    unfold condFalseOn
    dsimp only
    split
    · rename_i h
      rw [h, zero_mul]
      linarith [joint_split p A i x, hj false, hj true]
    · rename_i h; exact mul_div_cancel₀ _ h
  have h := weighted_rounding (hj false) (hj true) hr
    (hu false) (hu true) b
  rw [joint_split] at h
  exact h

theorem dyadic_local (hp : ∀ x, 0 ≤ p x) (m b : ℕ) : LocalAccuracy p (dyadic p m b) m b := by
  intro A i x
  exact local_of_joint hp A i x m b (fun s => down m (joint p A i x s))
    (fun _ => (down_bounds m (sum_nonneg fun y _ => hp y)).2.2)

variable {q : WindowRule L} {m b : ℕ}

/-- Sum over the records on A, whose true masses sum to one. -/
theorem window_average (hs : ∑ x, p x = 1) (hq : LocalAccuracy p q m b)
    (A : Finset (Site L)) (i : Site L) :
    (∑ x, p x * |condFalseOn p A i x - q.prob A i x|) ≤
      (2 : ℝ) ^ A.card * (1 / 2 ^ m) + 1 / 2 ^ b := by
  rw [← sum_fiberwise_of_maps_to (g := Paper.Seeded.Sampler.restrict A) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ z : ↥A → Bool, (1 / (2 : ℝ) ^ m + marginalDist p A z * (1 / 2 ^ b)) := by
      apply sum_le_sum
      intro z _
      have hf : univ.filter (fun x => Paper.Seeded.Sampler.restrict A x = z) =
          univ.filter (agreeOn A (pad A z)) := by
        ext x
        simp only [mem_filter, funext_iff, agreeOn_pad_iff Subset.rfl, Paper.Seeded.Sampler.restrict]
      rw [hf]
      have hc : ∀ x ∈ univ.filter (agreeOn A (pad A z)),
          p x * |condFalseOn p A i x - q.prob A i x| =
          p x * |condFalseOn p A i (pad A z) - q.prob A i (pad A z)| := by
        intro x hx
        have h := (mem_filter.mp hx).2
        rw [← condFalseOn_congr h, ← q.congr h]
      rw [sum_congr rfl hc, ← sum_mul]
      exact hq A i (pad A z)
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sampler_marginalDist_sum_one hs, one_mul,
        sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      rfl

private theorem delta_le (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : LocalAccuracy p q m b) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    q.delta p T w i ≤ deltaSite p T w i +
      2 * ((2 : ℝ) ^ (L * L) * (1 / 2 ^ m) + 1 / 2 ^ b) := by
  let A := retainedWindow T w i
  have hcard : A.card ≤ L * L := by simpa [Site] using card_le_univ A
  have hw := window_average hs hq A i
  have hle : (2 : ℝ) ^ A.card ≤ 2 ^ (L * L) := pow_le_pow_right₀ (by norm_num) hcard
  unfold WindowRule.delta deltaSite
  split
  · calc
      _ ≤ (∑ x, p x * |condSpinOn p (T ∩ pastOf i) i x - condSpinOn p A i x|) +
          2 * ∑ x, p x * |condFalseOn p A i x - q.prob A i x| := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_le_sum
        intro x _
        apply (mul_le_mul_of_nonneg_left
          (abs_sub_le _ (condSpinOn p A i x) (2 * q.prob A i x - 1)) (hp x)).trans
        rw [mul_add, show condSpinOn p A i x - (2 * q.prob A i x - 1) =
          2 * (condFalseOn p A i x - q.prob A i x) by unfold condSpinOn; ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact le_of_eq (by ring)
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw.trans
        (add_le_add (mul_le_mul_of_nonneg_right hle (by positivity)) le_rfl)) (by norm_num))
  · simp only [zero_add]; positivity

/-- Global error for the actual product of rounded transitions. -/
theorem tv_of_local (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : LocalAccuracy p q m b) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤
      (∑ i, deltaSite p T w i) / 2 +
        ↑(L * L) * ((2 : ℝ) ^ (L * L) * (1 / 2 ^ m) + 1 / 2 ^ b) := by
  apply (q.law_tv_bound hp hs T w).trans
  apply (div_le_div_of_nonneg_right (sum_le_sum fun i _ => delta_le hp hs hq T w i)
    (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    show Fintype.card (Site L) = L * L by simp [Site]]
  exact le_of_eq (by ring)

/-- Specialization to directly rounded joint masses. -/
theorem dyadic_tv (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (T : Finset (Site L)) (w m b : ℕ) :
    tv (marginalDist p T) ((dyadic p m b).law T w) ≤
      (∑ i, deltaSite p T w i) / 2 +
        ↑(L * L) * ((2 : ℝ) ^ (L * L) * (1 / 2 ^ m) + 1 / 2 ^ b) :=
  tv_of_local hp hs (dyadic_local hp m b) T w

/-- b bits for the coin, n+b bits for each joint mass. -/
def coinBits (n : ℕ) (ε : ℝ) : ℕ := ⌈log (4 * n / ε) / log 2⌉₊

theorem dyadic_budget {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    let b := coinBits n ε
    (n : ℝ) * ((2 : ℝ) ^ n * (1 / 2 ^ (n + b)) + 1 / 2 ^ b) ≤ ε / 2 := by
  intro b
  have hlog : log (4 * n / ε) ≤ (b : ℝ) * log 2 :=
    (div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp (Nat.le_ceil _)
  have h := (log_le_iff_le_exp (by positivity : (0 : ℝ) < 4 * n / ε)).mp hlog
  rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hε] at h
  rw [pow_add, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity : (2 : ℝ)^n ≠ 0)]
  rw [← add_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem measurable_down (b : ℕ) : Measurable (down b) := by
  have hcast : Measurable (fun k : ℕ => (k : ℝ)) := measurable_of_countable _
  exact (hcast.comp (measurable_id.mul measurable_const).nat_floor).div measurable_const

private theorem measurable_normalize {X : Type} [MeasurableSpace X] {u v : X → ℝ}
    (hu : Measurable u) (hv : Measurable v) : Measurable fun x => normalize (u x) (v x) := by
  have h : Measurable (fun x => max 0 (u x) + max 0 (v x)) := (measurable_const.max hu).add (measurable_const.max hv)
  exact Measurable.ite (measurableSet_eq_fun h measurable_const) measurable_const
    ((measurable_const.max hu).div h)

theorem measurable_dyadic {d : ℕ} (T : Finset (Site L)) (w m b : ℕ) (z : ↥T → Bool) :
    Measurable fun U => (dyadic (circuitBorn L d U) m b).law T w z := by
  refine Finset.measurable_prod T fun i _ => ?_
  have h (s : Bool) : Measurable fun U =>
      down m (joint (circuitBorn L d U) (retainedWindow T w i) i (pad T z) s) :=
    (measurable_down m).comp
      (Finset.measurable_sum _ fun y _ => (continuous_circuitBorn L d y).measurable)
  have hq : Measurable fun U =>
      (dyadic (circuitBorn L d U) m b).prob (retainedWindow T w i) i (pad T z) :=
    (measurable_down b).comp (measurable_normalize (h false) (h true))
  unfold WindowRule.kernel bit
  cases pad T z i
  · exact hq
  · exact measurable_const.sub hq

theorem integrable_rule_tv {d : ℕ} (T : Finset (Site L)) (w : ℕ)
    (q : Gates L d → WindowRule L)
    (hmq : ∀ z, Measurable fun U => (q U).law T w z) :
    Integrable (fun U => tv (marginalDist (circuitBorn L d U) T)
      ((q U).law T w)) (circuitHaar (Fin (circuitEdges L d).length)) := by
  have h : Measurable fun U => tv (marginalDist (circuitBorn L d U) T)
      ((q U).law T w) := by
    unfold tv
    refine (Finset.measurable_sum _ fun z _ => ?_).div measurable_const
    have hm : Measurable fun U => marginalDist (circuitBorn L d U) T z :=
      Finset.measurable_sum _ fun y _ => (continuous_circuitBorn L d y).measurable
    exact continuous_abs.measurable.comp (hm.sub (hmq z))
  refine Integrable.mono' (integrable_const 1) h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  let Q := q U
  have hnn : 0 ≤ tv (marginalDist (circuitBorn L d U) T) (Q.law T w) :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact tv_le_one_of_prob (sampler_marginalDist_nonneg (circuitBorn_nonneg L d U) T)
    (sampler_marginalDist_sum_one (circuitBorn_sum L d U) T) (Q.law_nonneg T w) (Q.law_sum_one T w)

theorem integrable_dyadic_tv {d : ℕ} (T : Finset (Site L)) (w m b : ℕ) :
    Integrable (fun U => tv (marginalDist (circuitBorn L d U) T)
      ((dyadic (circuitBorn L d U) m b).law T w)) (circuitHaar (Fin (circuitEdges L d).length)) :=
  integrable_rule_tv T w (fun U => dyadic (circuitBorn L d U) m b) (measurable_dyadic T w m b)

end
end Paper.Seeded.FinitePrecision
