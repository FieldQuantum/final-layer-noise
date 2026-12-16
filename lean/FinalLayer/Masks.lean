import FinalLayer.Decay

/-! S50. Expectations of the number of successful block rows. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real
noncomputable section

def trials (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | h+1, f => (1-p)*trials p h f + p*trials p h (fun k => f (k+1))

theorem trials_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (h : ℕ)
    {f g : ℕ → ℝ} (hfg : ∀ k ≤ h, f k ≤ g k) :
    trials p h f ≤ trials p h g := by
  induction h generalizing f g with
  | zero => exact hfg 0 le_rfl
  | succ h ih =>
    rw [trials, trials]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih fun k hk => hfg k (by omega)) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih fun k hk => hfg (k+1) (by omega)) hp)

theorem trials_geometric (p u v q : ℝ) (h : ℕ) :
    trials p h (fun k => u + v*q^k) = u + v*(1-(1-q)*p)^h := by
  induction h generalizing v with
  | zero => simp [trials]
  | succ h ih =>
    have hq : (fun k : ℕ => u+v*q^(k+1)) = (fun k => u+v*q*q^k) := by
      funext k
      rw [pow_succ]
      ring
    rw [trials, hq, ih, ih, pow_succ]
    ring

theorem success_lower {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (N : ℕ) :
    min 1 ((N:ℝ)*γ)/2 ≤ 1-(1-γ)^N := by
  let x := (N:ℝ)*γ
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : 1-γ ≤ exp (-γ) := by linarith [add_one_le_exp (-γ)]
  have he := pow_le_pow_left₀ (sub_nonneg.mpr h1) hh N
  rw [← exp_nat_mul, mul_neg, exp_neg] at he
  have hi : (exp x)⁻¹ ≤ (x+1)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0 < x+1 by linarith) (add_one_le_exp x)
  have hu : min 1 x / 2 ≤ 1 - (x+1)⁻¹ := by
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ (by linarith : 0 < x+1)]
    rcases le_total 1 x with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  exact hu.trans (sub_le_sub_left (he.trans hi) _)

theorem success_bounds {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (N : ℕ) :
    0 ≤ 1-(1-γ)^N ∧ 1-(1-γ)^N ≤ 1 := by
  have h := sub_nonneg.mpr h1
  exact ⟨sub_nonneg.mpr (pow_le_one₀ h (by linarith)), sub_le_self _ (pow_nonneg h _)⟩

theorem cap_mgf {p κ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (h w : ℕ) :
    trials p h (fun k => exp (-κ * (min k w : ℕ))) ≤
      exp (-κ*w) + (1-(1-exp (-κ))*p)^h := by
  have hb : ∀ k : ℕ, k ≤ h →
      exp (-κ * (min k w : ℕ)) ≤ exp (-κ*w) + 1 * exp (-κ)^k := by
    intro k _
    rw [one_mul, ← exp_nat_mul, mul_comm (k:ℝ)]
    rcases le_total k w with hz | hz
    · rw [min_eq_left hz]; exact le_add_of_nonneg_left (exp_pos _).le
    · rw [min_eq_right hz]; exact le_add_of_nonneg_right (exp_pos _).le
  have ht := trials_mono hp hp' h hb
  rwa [trials_geometric, one_mul] at ht

theorem power_tail {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hp' : p ≤ 1) (h : ℕ) :
    (1-(1-q)*p)^h ≤ exp (-((1-q)*p*h)) := by
  have h0 : 0 ≤ 1-(1-q)*p := by nlinarith
  have hl : 1-(1-q)*p ≤ exp (-((1-q)*p)) := by linarith [add_one_le_exp (-((1-q)*p))]
  have he := pow_le_pow_left₀ h0 hl h
  rwa [← exp_nat_mul, mul_neg, mul_comm (h:ℝ)] at he

theorem physical_scale {γ q ρ c D : ℝ} {n N w h : ℕ}
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hq : q ≤ 1) (hr : 0 ≤ ρ) (hc : 0 ≤ c)
    (hrate : c*D ≤ (1-q)*ρ/2)
    (hw : (w : ℝ) ≤ D*N) (hn : (n : ℝ) ≤ D*N^2) (hh : ρ*N ≤ h) :
    c * min (w:ℝ) (n*γ) ≤ (1-q)*(1-(1-γ)^N)*h := by
  have ha := sub_nonneg.mpr hq
  have hs := success_lower h0 h1 N
  have hp := mul_le_mul_of_nonneg_left hs ha
  have hm : 0 ≤ min 1 ((N:ℝ)*γ) := by positivity
  apply le_trans _ (mul_le_mul hp hh (by positivity)
    (mul_nonneg ha (success_bounds h0 h1 N).1))
  rcases le_total 1 ((N:ℝ)*γ) with hN | hN
  · rw [min_eq_left hN]
    apply (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hw) hc).trans
    nlinarith [mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) N)]
  · rw [min_eq_right hN]
    have hu := (min_le_right (w:ℝ) ((n:ℝ)*γ)).trans (mul_le_mul_of_nonneg_right hn h0)
    apply (mul_le_mul_of_nonneg_left hu hc).trans
    have hx := mul_le_mul_of_nonneg_right hrate (by positivity : 0 ≤ (N:ℝ)^2*γ)
    linarith

theorem mask_tail {γ κ ρ c D : ℝ} {n N w h : ℕ}
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hk : 0 < κ) (hr : 0 ≤ ρ) (hc : 0 ≤ c)
    (hck : c ≤ κ) (hrate : c*D ≤ (1-exp (-κ))*ρ/2)
    (hw : (w : ℝ) ≤ D*N) (hn : (n : ℝ) ≤ D*N^2) (hh : ρ*N ≤ h) :
    trials (1-(1-γ)^N) h (fun k => exp (-κ * (min k w : ℕ))) ≤
    2*exp (-c*w) + exp (-c*(n*γ)) := by
  obtain ⟨hp, hp'⟩ := success_bounds h0 h1 N
  have hq : exp (-κ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hs := physical_scale h0 h1 hq hr hc hrate hw hn hh
  have he : exp (-κ*w) ≤ exp (-c*w) := by
    rw [exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hck) (by positivity)
  have hm : exp (-(c * min (w : ℝ) (n*γ))) ≤ exp (-c*w) + exp (-c*(n*γ)) := by
    rw [← neg_mul]
    rcases le_total (w : ℝ) (n*γ) with hx | hx
    · rw [min_eq_left hx]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [min_eq_right hx]; exact le_add_of_nonneg_left (exp_pos _).le
  have ht := (power_tail (exp_pos (-κ)).le hp hp' h).trans
    ((exp_le_exp.mpr (neg_le_neg hs)).trans hm)
  exact (cap_mgf hp hp' h w).trans ((add_le_add he ht).trans (by linarith))

end
end FinalLayer
