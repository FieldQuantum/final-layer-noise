import Paper.MaskAverage
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Methods and S4, the exact one-target bounds

The physical comparison controls the mean spin shift at a retained site,
with zero for a lost target. The binary error is half that shift. We keep
the chord constant of S22b all the way through the bound at a given site.
-/
set_option autoImplicit false
namespace Paper.Methods
open Finset Real BandAudit
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure Paper.BandChain

noncomputable section

variable {L d N w M f b t : ℕ} {γ a p D : ℝ}

theorem xi_lt_alpha (P : Parameters) : P.ξ < alpha P := by
  have hx := (exp_pos _).trans_le P.window
  have hr := hx.trans P.gap
  have he : P.η < P.η / P.r :=
    (lt_div_iff₀ hr).mpr (mul_lt_of_lt_one_right P.mix P.strict)
  have h1 := mul_nonneg (sub_nonneg.mpr P.mix_le)
    (sub_nonneg.mpr (P.gap.trans P.strict).le)
  unfold alpha
  linarith [mul_lt_mul_of_pos_right he hx]

theorem cap_order (w f t z : ℕ) :
    let s := min f w
    let t' := min t (w-s)
    let j := min z (w-s-t')
    s+t'+j = min w (f+t+z) := by
  dsimp only
  omega

theorem cap_power (ha : 0 ≤ a) (ha' : a ≤ 1) (w h : ℕ) :
    a^min w h = max (a^w) (a^h) ∧ a^min w h ≤ a^w + a^h := by
  have he : a^min w h = max (a^w) (a^h) := by
    rcases le_total w h with hw | hw
    · rw [min_eq_left hw,max_eq_left (pow_le_pow_of_le_one ha ha' hw)]
    · rw [min_eq_right hw,max_eq_right (pow_le_pow_of_le_one ha ha' hw)]
  exact ⟨he,he.trans_le (max_le (le_add_of_nonneg_right (pow_nonneg ha h))
    (le_add_of_nonneg_left (pow_nonneg ha w)))⟩

theorem row_chord {x : ℝ} (hx : 0 ≤ x) :
    (1 - exp (-1)) * min x 1 ≤ 1 - exp (-x) := by
  rcases le_total x 1 with hu | hu
  · have h := convexOn_exp.2 (Set.mem_univ (-1:ℝ)) (Set.mem_univ 0)
      hx (sub_nonneg.mpr hu) (by ring)
    simp only [smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, exp_zero] at h
    rw [min_eq_left hu]
    linarith
  · rw [min_eq_right hu, mul_one]
    exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hu)) _

theorem success_exponential (h1 : γ ≤ 1) (N : ℕ) :
    1 - exp (-(γ*N)) ≤ 1 - (1-γ)^N := by
  have h := pow_le_pow_left₀ (sub_nonneg.mpr h1)
    (show 1-γ ≤ exp (-γ) by linarith [add_one_le_exp (-γ)]) N
  rw [← exp_nat_mul, mul_neg, mul_comm (N:ℝ)] at h
  exact sub_le_sub_left h _

theorem row_success (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (N : ℕ) :
    (1 - exp (-1)) * min (γ*N) 1 ≤ 1 - (1-γ)^N :=
  (row_chord (by positivity)).trans (success_exponential h1 N)

theorem loss_rows (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hD : 1 ≤ D)
    (hN : (L:ℝ) ≤ D * N) (hM : (L:ℝ) ≤ 2 * D * M) :
    (1 - exp (-1))/(2*D^2) * min ((L:ℝ)^2 * γ) L ≤
      (1-(1-γ)^N) * (M:ℝ) := by
  have hD0 := zero_lt_one.trans_le hD
  have hs : 0 ≤ 1 - exp (-1) := sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
  have hp : min ((L:ℝ)^2 * γ) L ≤ 2*D^2 * (min (γ*N) 1 * M) := by
    rcases le_total (γ*N) 1 with h | h
    · rw [min_eq_left h]
      refine (min_le_left _ _).trans ?_
      have hc := mul_le_mul_of_nonneg_right
        (mul_le_mul hN hM (by positivity) (by positivity)) h0
      rw [sq]
      exact hc.trans_eq (by ring)
    · rw [min_eq_right h, one_mul]
      refine (min_le_right _ _).trans (hM.trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by nlinarith : D ≤ D^2) (by norm_num)) (Nat.cast_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (row_success h0 h1 N) (Nat.cast_nonneg M))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hp hs).trans_eq (by ring)

theorem exponent_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (f t b : ℕ) :
    ((f:ℝ) + t + p * (f+b : ℕ))/2 ≤ (f:ℝ) + t + p*b := by
  push_cast
  linarith [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α := ℝ) f),
    mul_nonneg hp (Nat.cast_nonneg (α := ℝ) b), Nat.cast_nonneg (α := ℝ) t]

theorem power_exponential (ha : 0 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1) (f t b : ℕ) :
    a^(f+t) * (1-p+p*a)^b ≤ exp (-(1-a) * ((f:ℝ) + t + p*b)) := by
  have h : 1-p+p*a = 1-(1-a)*p := by ring
  have hq : 0 ≤ 1-p+p*a := add_nonneg (sub_nonneg.mpr hp') (mul_nonneg hp ha)
  have he := pow_le_pow_left₀ ha
    (show a ≤ exp (-(1-a)) by linarith [add_one_le_exp (-(1-a))]) (f+t)
  rw [h] at hq ⊢
  refine (mul_le_mul he (power_tail ha hp hp' b) (pow_nonneg hq _) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul, ← exp_add]
  push_cast
  congr 1
  ring

theorem s22b (ha : 0 ≤ a) (ha' : a ≤ 1) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hD : 1 ≤ D) (hN : (L:ℝ) ≤ D*N) (hM : (L:ℝ) ≤ 2*D*(f+b : ℕ)) (t : ℕ) :
    let p := 1-(1-γ)^N
    let τ := 1-a
    let κ := τ*(1-exp (-1))/(4*D^2)
    a^(f+t)*(1-p+p*a)^b ≤
      exp (-τ*((f:ℝ)+t)/2) * exp (-κ*min ((L:ℝ)^2*γ) L) := by
  intro p τ κ
  obtain ⟨hp,hp'⟩ := success_bounds h0 h1 N
  have h := loss_rows h0 h1 hD hN hM
  refine (power_exponential ha hp hp' f t b).trans ?_
  rw [← exp_add, exp_le_exp]
  have hj := exponent_bound hp hp' f t b
  have hk := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha')
  have he : κ = (1-a) * ((1-exp (-1))/(2*D^2)) / 2 := by
    unfold κ τ
    ring
  rw [he]
  unfold τ
  linarith only [hk, mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr ha')]

theorem s22a (P : Parameters) (hd : 2 ≤ d)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hu : ∀ k : ℕ, 0 < k → k ≤ (side d)^2 → P.η ≤ lossRate k P.r)
    (i : Site L) (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (hleaf : WholeCost.Deleted d P.B P.lam P.v) :
    let N := N_of_Ld L d
    let f := N - ((blockOf L d i).1 + 1)
    let t := N - ((blockOf L d i).2 + 1)
    let b := pastCount L d w f
    let p := 1-(1-γ)^N
    let a := alpha P
    blockCost L d w γ i ≤ 2*P.B*capMean a p b f t w ∧
      2*P.B*capMean a p b f t w ≤ 2*P.B*(a^w+a^(f+t)*(1-p+p*a)^b) := by
  intro N f t b p a
  obtain ⟨x,hx,ht⟩ := MaskAverage.block_error_trials P hd h0 h1 hu i hw hbig hwin hleaf
  obtain ⟨hp,hp'⟩ := success_bounds h0 h1 N
  refine ⟨hx.trans (one_target x ht P.leaf_nn P.discount P.discount_le
    ((exp_pos _).trans_le P.window) P.mix P.mix_le P.gap P.strict
    (window_budget w hwin P.window) hp hp'), ?_⟩
  rw [show 1-p+p*a = 1-(1-a)*p by ring]
  exact mul_le_mul_of_nonneg_left (capped hp hp' (alpha_bounds P).1.le b f t w)
    (mul_nonneg (by norm_num) P.leaf_nn)

/-- Merge the physical target estimate with the sharp scalar loss rate.
No positive lower bound on the success probability is needed. -/
theorem target (P : Parameters) (hd : 2 ≤ d)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hu : ∀ k : ℕ, 0 < k → k ≤ (side d)^2 → P.η ≤ lossRate k P.r)
    (i : Site L) (hw : 4*w ≤ L) (hbig : 12*side d ≤ L)
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1)
    (hleaf : WholeCost.Deleted d P.B P.lam P.v) :
    let N := N_of_Ld L d
    let f := N - ((blockOf L d i).1 + 1)
    let t := N - ((blockOf L d i).2 + 1)
    let b := pastCount L d w f
    let p := 1-(1-γ)^N
    let a := alpha P
    let τ := 1-a
    let κ := τ*(1-exp (-1))/(4*(side d : ℝ)^2)
    let E := 2*P.B*(a^w+a^(f+t)*(1-p+p*a)^b)
    blockCost L d w γ i / 2 ≤ E ∧
      E ≤ 2*P.B*(a^w + exp (-τ*((f:ℝ)+t)/2) * exp (-κ*min ((L:ℝ)^2*γ) L)) := by
  intro N f t b p a τ κ E
  have hd1 : 1 ≤ d := by omega
  have hN : 1 ≤ N := grid_nonempty hd1 hbig
  have hf : f < N := by unfold f; omega
  have hwidth := rowStart_le hd1 hN N
  rw [rowStart_end hd1 hN] at hwidth
  have hm : L ≤ 2*side d*(f+b) := by
    have h := complete_rows_lower hd1 (show N - (f+1) < N by omega) hw hbig
    rw [outsideRows_card, show N - (N - (f+1) + 1) = f by omega,
      Nat.add_comm (pastRows _ _ _ _).card] at h
    exact h
  obtain ⟨hA,hB⟩ := s22a P hd h0 h1 hu i hw hbig hwin hleaf
  have hD : (1:ℝ) ≤ side d := by exact_mod_cast side_pos hd1
  have hc : 0 ≤ 2*P.B := mul_nonneg (by norm_num) P.leaf_nn
  have ha : 0 ≤ a := (alpha_bounds P).1.le
  have hp : 0 ≤ 1-p+p*a :=
    add_nonneg (sub_nonneg.mpr (success_bounds h0 h1 N).2)
      (mul_nonneg (success_bounds h0 h1 N).1 ha)
  have he : 0 ≤ E := mul_nonneg hc (add_nonneg (pow_nonneg ha _)
    (mul_nonneg (pow_nonneg ha _) (pow_nonneg hp _)))
  have hb : blockCost L d w γ i ≤ E := hA.trans hB
  refine ⟨by linarith only [he,hb], mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (s22b ha (alpha_bounds P).2.le h0 h1 hD
      (N := N) (L := L) (f := f) (b := b) ?_ ?_ t)) hc⟩
  · exact_mod_cast hwidth
  · exact_mod_cast hm

end
end Paper.Methods
