import Paper.SpecialBounds

/-! Additive transfer from the exact moving-window TV to a rounded sweep.
We keep the part of each path shared by the target and exact sweep. The
fraction lost on rounding is charged under the target law, so it suffices
to know the marginal error on each window. No prefix error bound is used. -/

set_option autoImplicit false
namespace Paper.RoundingBridge
open Finset FinalLayer MeasureTheory
open Paper.Circuit Paper.Sampler Paper.MainTheorems Paper.FinitePrecision
open Paper.GatePrecision Paper.IntegerQuery Paper.Consequences
open Paper.SpecialUnitary Paper.HaarMeasure Paper.AdaptiveWindow
noncomputable section

/-- Fraction of exact mass missing after rounding. At zero mass this is zero. -/
private def loss (u v : ℝ) := max (u-v) 0 / u

private lemma loss_nonneg {u : ℝ} (hu : 0 ≤ u) (v : ℝ) : 0 ≤ loss u v :=
  div_nonneg (le_max_right _ _) hu

private lemma mul_loss {u v : ℝ} (hv : 0 ≤ v) : u * loss u v = max (u-v) 0 := by
  by_cases h : u = 0
  · rw [h, zero_mul, max_eq_right (by linarith)]
  · exact mul_div_cancel₀ _ h

private lemma product_lower {ι : Type} (t : Finset ι) {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    (∏ i ∈ t, u i) * (1 - ∑ i ∈ t, loss (u i) (v i)) ≤ ∏ i ∈ t, v i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    let a := loss (u i) (v i)
    let b := ∑ j ∈ t, loss (u j) (v j)
    have ha : 0 ≤ a := loss_nonneg (hu i) _
    have hb : 0 ≤ b := sum_nonneg fun j _ => loss_nonneg (hu j) _
    have he : u i * (1-a) = u i - max (u i-v i) 0 := by
      rw [mul_sub, mul_one, show u i * a = _ from mul_loss (hv i)]
    have h₀ : 0 ≤ u i * (1-a) := he.ge.trans' (sub_nonneg.mpr
      (max_le (sub_le_self _ (hv i)) (hu i)))
    have h₁ : u i * (1-a) ≤ v i := by rw [he]; linarith [le_max_left (u i-v i) 0]
    calc
      _ ≤ (u i * ∏ j ∈ t, u j) * ((1-a)*(1-b)) :=
        mul_le_mul_of_nonneg_left (show 1 - (a+b) ≤ _ by nlinarith)
          (mul_nonneg (hu i) (prod_nonneg fun j _ => hu j))
      _ = u i * (1-a) * ((∏ j ∈ t, u j) * (1-b)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ih h₀).trans
        (mul_le_mul_of_nonneg_right h₁ (prod_nonneg fun j _ => hv j))

private lemma common_lower {ι : Type} (t : Finset ι) {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) {P : ℝ} (hP : 0 ≤ P) :
    min P (∏ i ∈ t, u i) - P * (∑ i ∈ t, loss (u i) (v i)) ≤
      min P (∏ i ∈ t, v i) := by
  let b := ∑ i ∈ t, loss (u i) (v i)
  have hb : 0 ≤ b := sum_nonneg fun i _ => loss_nonneg (hu i) _
  have h₁ := min_le_left P (∏ i ∈ t, u i)
  refine le_min ((sub_le_self _ (mul_nonneg hP hb)).trans h₁) ?_
  rcases le_total b 1 with h | h
  · apply le_trans _ (product_lower t hu hv)
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right P (∏ i ∈ t, u i)) (sub_nonneg.mpr h)
    have h₃ := mul_le_mul_of_nonneg_right h₁ hb
    unfold b at h₂ h₃
    linarith
  · exact (sub_nonpos.mpr (h₁.trans (le_mul_of_one_le_right hP h))).trans
      (prod_nonneg fun i _ => hv i)

private lemma tv_overlap {X : Type} [Fintype X] {P Q : X → ℝ}
    (hP : ∑ x, P x = 1) (hQ : ∑ x, Q x = 1) :
    tv P Q = 1 - ∑ x, min (P x) (Q x) := by
  have h (x) : |P x - Q x| = P x + Q x - 2 * min (P x) (Q x) := by
    rcases le_total (P x) (Q x) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [tv, h]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hP, hQ]
  ring

variable {L : ℕ} {p : (Site L → Bool) → ℝ} {q : WindowRule L}

private def missing (p : (Site L → Bool) → ℝ) (q : WindowRule L)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) :=
  loss (condBitOn p A i x (x i)) (q.kernel A i x (x i))

private lemma joint_eq (hp : ∀ x, 0 ≤ p x) (A : Finset (Site L)) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    joint p A i x s = marginalOn p A x * condBitOn p A i x s := by
  have hf : joint p A i x false = marginalOn p A x * condFalseOn p A i x := by
    unfold condFalseOn
    dsimp only
    split
    · rename_i h
      rw [h, zero_mul]
      have hj (b) : 0 ≤ joint p A i x b := sum_nonneg fun y _ => hp y
      linarith [joint_split p A i x, hj false, hj true]
    · rename_i h
      exact (mul_div_cancel₀ _ h).symm
  cases s
  · exact hf
  · change _ = _ * (1-condFalseOn p A i x)
    rw [mul_sub, mul_one, ← hf]
    linarith [joint_split p A i x]

/-- Conditioning on a true window record cancels the denominator in the loss.
The two positive parts add to the absolute difference of Bernoulli parameters. -/
private lemma loss_record (hp : ∀ x, 0 ≤ p x) (q : WindowRule L)
    (A : Finset (Site L)) (i : Site L) (x : Site L → Bool) :
    ∑ y ∈ univ.filter (agreeOn A x), p y * missing p q A i y =
      marginalOn p A x * |condFalseOn p A i x - q.prob A i x| := by
  let u := condBitOn p A i x
  let v := q.kernel A i x
  have step (s : Bool) :
      ∑ y ∈ (univ.filter (agreeOn A x)).filter (fun y => y i = s),
        p y * missing p q A i y = marginalOn p A x * max (u s - v s) 0 := by
    rw [filter_filter]
    calc
      _ = joint p A i x s * loss (u s) (v s) := by
        rw [joint, sum_mul]
        apply sum_congr rfl
        intro y hy
        obtain ⟨ha, he⟩ := (mem_filter.mp hy).2
        rw [missing, he, ← condBitOn_congr ha, ← q.kernel_congr ha]
      _ = _ := by
        rw [joint_eq hp, mul_assoc, mul_loss (q.kernel_nonneg _ _ _ _)]
  rw [← sum_fiberwise_of_maps_to (g := fun y => y i) (fun _ _ => mem_univ _)]
  simp_rw [step, ← mul_sum]
  congr 1
  simp only [Fintype.sum_bool, u, v, condBitOn, WindowRule.kernel, bit,
    Bool.false_eq_true, ↓reduceIte]
  rcases le_total (condFalseOn p A i x) (q.prob A i x) with h|h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private lemma average_loss (hp : ∀ x, 0 ≤ p x) (q : WindowRule L)
    (A : Finset (Site L)) (i : Site L) :
    ∑ x, p x * missing p q A i x = ∑ x, p x * |condFalseOn p A i x - q.prob A i x| := by
  rw [← sum_fiberwise_of_maps_to (g := Paper.Sampler.restrict A) (fun _ _ => mem_univ _)]
  conv_rhs =>
    rw [← sum_fiberwise_of_maps_to (g := Paper.Sampler.restrict A) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro z _
  have hf : univ.filter (fun x => Paper.Sampler.restrict A x = z) =
      univ.filter (agreeOn A (pad A z)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, funext_iff, agreeOn_pad_iff Subset.rfl,
      Paper.Sampler.restrict]
  rw [hf, loss_record hp, marginalOn, sum_mul]
  apply sum_congr rfl
  intro y hy
  have ha := (mem_filter.mp hy).2
  rw [condFalseOn_congr ha, q.congr ha]

private lemma marginal_loss (hp : ∀ x, 0 ≤ p x) (q : WindowRule L)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) (hi : i ∈ T) :
    (∑ z, marginalDist p T z * missing p q (retainedWindow T w i) i (pad T z)) =
      ∑ x, p x * |condFalseOn p (retainedWindow T w i) i x - q.prob (retainedWindow T w i) i x| := by
  rw [← average_loss hp]
  conv_rhs =>
    rw [← sum_fiberwise_of_maps_to (g := Paper.Sampler.restrict T) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro z _
  have hf : univ.filter (fun x => Paper.Sampler.restrict T x = z) =
      univ.filter (agreeOn T (pad T z)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, funext_iff, agreeOn_pad_iff Subset.rfl,
      Paper.Sampler.restrict]
  rw [hf, marginalDist, marginalOn, sum_mul]
  apply sum_congr rfl
  intro y hy
  have ha := (mem_filter.mp hy).2
  have hw : agreeOn (retainedWindow T w i) (pad T z) y := fun j hj => ha j (mem_inter.mp hj).1
  unfold missing
  rw [ha i hi, condBitOn_congr hw, q.kernel_congr hw]

/-- For any normalized moving-window rule, the additional TV is bounded by
the sum of the local TV errors under the true window records. This holds
even when the exact window law differs from the target marginal. -/
theorem tv_additive (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (q : WindowRule L) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤
      tv (marginalDist p T) (rowSampler p T w) +
        ∑ i ∈ T, ∑ x, p x * |condFalseOn p (retainedWindow T w i) i x -
                              q.prob (retainedWindow T w i) i x| := by
  have ht (z : ↥T → Bool) : min (marginalDist p T z) (rowSampler p T w z) -
      marginalDist p T z * (∑ i ∈ T, missing p q (retainedWindow T w i) i (pad T z)) ≤
      min (marginalDist p T z) (q.law T w z) :=
    common_lower T
      (fun i => condBitOn_nonneg hp (retainedWindow T w i) i (pad T z) (pad T z i))
      (fun i => q.kernel_nonneg (retainedWindow T w i) i (pad T z) (pad T z i))
      (sampler_marginalDist_nonneg hp T z)
  have h := sum_le_sum (s := univ) (fun z _ => ht z)
  rw [sum_sub_distrib] at h
  simp_rw [mul_sum] at h
  have ha : (∑ z, ∑ i ∈ T,
        marginalDist p T z * missing p q (retainedWindow T w i) i (pad T z)) =
      ∑ i ∈ T, ∑ x, p x * |condFalseOn p (retainedWindow T w i) i x -
                              q.prob (retainedWindow T w i) i x| := by
    rw [sum_comm]
    exact sum_congr rfl (marginal_loss hp q T w)
  rw [ha] at h
  rw [tv_overlap (sampler_marginalDist_sum_one hs T) (q.law_sum_one T w),
    tv_overlap (sampler_marginalDist_sum_one hs T) (rowSampler_sum_one hp hs T w)]
  linarith

/-- Direct additive budget for joint-mass accuracy and finite coins. -/
theorem tv_of_accuracy (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) {m b : ℕ}
    (hq : LocalAccuracy p q m b) (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (q.law T w) ≤
      tv (marginalDist p T) (rowSampler p T w) +
        ↑(L * L) * ((2 : ℝ) ^ (L * L) * (1 / 2 ^ m) + 1 / 2 ^ b) := by
  apply (tv_additive hp hs q T w).trans
  apply add_le_add le_rfl
  have hc (A : Finset (Site L)) : A.card ≤ L * L := by simpa [Site] using card_le_univ A
  have he (i : Site L) := (window_average hs hq (retainedWindow T w i) i).trans
    (add_le_add (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hc _)) (by positivity)) le_rfl)
  apply (sum_le_sum (s := T) (fun i _ => he i)).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc _)) (by positivity)

/-- For every input circuit and supplied mask, rounding the gate entries and
using independent finite words costs at most ε/2 beyond the ideal window TV. -/
theorem maskTV_le {d : ℕ} (hn : 0 < L * L) (w : ℕ) {ε : ℝ} (hε : 0 < ε)
    (S : Finset (Site L)) (U : Gates L d) :
    maskTV L d w (coinBits (L*L) ε) S U ≤
      tv (marginalDist (circuitBorn L d U) (univ \ S))
        (rowSampler (circuitBorn L d U) (univ \ S) w) + ε/2 := by
  rw [maskTV, seedLaw_eq]
  exact (tv_of_accuracy (circuitBorn_nonneg L d U) (circuitBorn_sum L d U)
    (rule_accuracy U _ _) _ _).trans (add_le_add le_rfl (dyadic_budget hn hε))

/-- Only the ideal TV is transferred between the two Haar ensembles.
The dyadic approximation may depend on a gate's phase. -/
theorem shifted_transfer (L d w : ℕ) (γ : ℝ) (W : Gates L d) :
    let μ := productHaar (CircuitIndex L d)
    Integrable (fun A => retainedTV L d w γ (W * embed A)) μ ∧
      (∫ A, retainedTV L d w γ (W * embed A) ∂μ) = retainedError L d w γ := by
  intro μ
  have hi : Integrable (retainedTV L d w γ) (circuitHaar (CircuitIndex L d)) :=
    integrable_finset_sum _ fun S _ => (integrable_tv_retained (univ \ S) w).const_mul _
  have hp (V U : Gates L d) (e : SamePhase V U) :
      retainedTV L d w γ V = retainedTV L d w γ U := by
    unfold retainedTV
    rw [born_eq e]
  rw [retainedError_integral]
  exact transfer hi hp W

theorem ideal_transfer (L d w : ℕ) (γ : ℝ) :
    let μ := productHaar (CircuitIndex L d)
    Integrable (fun A => retainedTV L d w γ (embed A)) μ ∧
      (∫ A, retainedTV L d w γ (embed A) ∂μ) = retainedError L d w γ := by
  simpa only [one_mul] using shifted_transfer L d w γ 1

theorem weighted_pointwise {d : ℕ} (hn : 0 < L * L) (w : ℕ) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (U : Gates L d) :
    (∑ S, maskWeight γ S * maskTV L d w (coinBits (L*L) ε) S U) ≤
      retainedTV L d w γ U + ε/2 := by
  have hm : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← powerset_univ]
    exact mask_normalized γ
  have hx := sum_le_sum (s := univ) fun S _ =>
    mul_le_mul_of_nonneg_left (maskTV_le (d := d) hn w hε S U)
      (show 0 ≤ maskWeight γ S from mul_nonneg (pow_nonneg hγ _)
        (pow_nonneg (sub_nonneg.mpr hγ') _))
  simp_rw [mul_add] at hx
  rw [sum_add_distrib, ← sum_mul, hm, one_mul] at hx
  exact hx

/-- Independent Bernoulli masks and the product SU(4) ensemble. The sum is
outside the integral to allow conditioning on the number of missing sites. -/
theorem weighted_su (d : ℕ) (hn : 0 < L * L) (w : ℕ) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    let μ := productHaar (CircuitIndex L d)
    (∑ S, maskWeight γ S * ∫ A, maskTV L d w (coinBits (L*L) ε) S (embed A) ∂μ) ≤
      (∫ A, retainedTV L d w γ (embed A) ∂μ) + ε/2 := by
  intro μ
  let f := fun S A => maskTV L d w (coinBits (L*L) ε) S (embed A)
  let g := fun A => retainedTV L d w γ (embed A)
  have hi (S) : Integrable (f S) μ := by
    simpa only [one_mul] using mask_integrable L d w (coinBits (L*L) ε) S 1
  have hg : Integrable g μ := (ideal_transfer L d w γ).1
  have h (A) : (∑ S, maskWeight γ S * f S A) ≤ g A + ε/2 :=
    weighted_pointwise hn w hε hγ hγ' (embed A)
  have hsum : Integrable (fun A => ∑ S, maskWeight γ S * f S A) μ :=
    integrable_finset_sum _ fun S _ => (hi S).const_mul _
  have hb := integral_mono hsum (hg.add (integrable_const _)) h
  simp only [Pi.add_apply] at hb
  rw [integral_finset_sum _ (fun S _ => (hi S).const_mul _),
    integral_add hg (integrable_const _)] at hb
  simp_rw [integral_const_mul] at hb
  simpa [μ] using hb

end
end Paper.RoundingBridge
