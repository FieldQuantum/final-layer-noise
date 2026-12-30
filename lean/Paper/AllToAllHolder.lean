import Paper.AllToAllDepth
import Paper.AllToAllExposure
import Mathlib.Analysis.MeanInequalities

/-! # S8 interpolation with the manuscript's exponents

The explicit depth estimate in AllToAllDepth uses elementary exponential
bounds. Here we also prove the sharper recurrence with the exact
square-root crossing constant and the stated Hölder exponents. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Finset Real
noncomputable section

def crossBase : ℝ := √(9/10)
def crossExponent : ℝ := -log crossBase / log 2

theorem crossBase_bounds : 1/2 < crossBase ∧ crossBase < 1 := by
  unfold crossBase
  constructor
  · exact (lt_sqrt (by norm_num)).mpr (by norm_num)
  exact (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

theorem crossBase_pos : 0 < crossBase := lt_trans (by norm_num) crossBase_bounds.1

theorem crossExponent_bounds : 0 < crossExponent ∧ crossExponent < 1 := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  refine ⟨div_pos (neg_pos.mpr (log_neg crossBase_pos crossBase_bounds.2)) ht,?_⟩
  have h := log_lt_log (by norm_num) crossBase_bounds.1
  rw [one_div,log_inv] at h
  rw [crossExponent,div_lt_iff₀ ht]
  linarith

theorem crossExponent_pow : (1/2 : ℝ)^crossExponent = crossBase := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2),one_div,log_inv,crossExponent]
  rw [show -log 2 * (-log crossBase / log 2) = log crossBase by field_simp,exp_log crossBase_pos]

theorem split_weight {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x * crossBase^k =
      (x * (1/2 : ℝ)^k)^crossExponent * x^(1-crossExponent) := by
  rw [mul_rpow hx (by positivity),← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
    mul_comm (k:ℝ),rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),crossExponent_pow,
    mul_right_comm (x^crossExponent),← rpow_add_of_nonneg hx crossExponent_bounds.1.le
      (sub_nonneg.mpr crossExponent_bounds.2.le),add_sub_cancel, rpow_one]

private theorem rpow_cancel {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    (x ^ a) ^ a⁻¹ = x := by rw [← rpow_mul hx,mul_inv_cancel₀ ha.ne',rpow_one]

variable {V : Type} [LinearOrder V] [Fintype V]

theorem layerFactor_exact (heven : Even (Fintype.card V)) (H : Finset V) :
    layerFactor H ≤ crossBase^(min H.card Hᶜ.card) := by
  let k := min H.card Hᶜ.card
  have hb : crossBase^2 = 9/10 := sq_sqrt (by norm_num)
  have h := normalized_crossing_bound (W := univ) (by rwa [card_univ]) H
  simp only [smaller,univ_inter,← multiplier_eq] at h
  have hm : layerFactor H = pairingAvg univ (multiplier H) := by
    rw [layerFactor,avg,Fintype.card_coe,sum_coe_sort]
    rfl
  rw [hm]
  apply h.trans
  rw [← hb,← pow_mul]
  exact pow_le_pow_of_le_one crossBase_pos.le crossBase_bounds.2.le
    (show k ≤ 2*((k+1)/2) by omega)

/-- Hölder interpolation using the exact trace identity and the total mass. -/
theorem holder_mass (heven : Even (Fintype.card V)) (d : ℕ) :
    (∑ H : Finset V, weights d H * crossBase^H.card) ≤ (Z V d)^(1-crossExponent) := by
  let F (H : Finset V) := weights d H * (1/2:ℝ)^H.card
  have hn (H : Finset V) : 0 ≤ F H := mul_nonneg (weights_nonneg _ _) (by positivity)
  obtain ⟨ha,hb⟩ := crossExponent_bounds
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ
    (Real.HolderConjugate.inv_one_sub_inv ha hb)
    (fun H _ => Real.rpow_nonneg (hn H) crossExponent)
    (fun H _ => Real.rpow_nonneg (weights_nonneg d H) (1-crossExponent))
  simp_rw [rpow_cancel (hn _) ha,rpow_cancel (weights_nonneg d _) (sub_pos.mpr hb)] at h
  have ht : ∑ H, F H = 1 := weights_trace heven d
  rw [ht,one_rpow,one_mul,one_div,inv_inv] at h
  simp_rw [split_weight (weights_nonneg d _)]
  exact h

theorem exact_mass_step (heven : Even (Fintype.card V)) (d : ℕ) :
    Z V (d+1) ≤ 2 * (Z V d)^(1-crossExponent) := by
  rw [Z_succ]
  have hh : (∑ H : Finset V, weights d H * crossBase^Hᶜ.card) =
      ∑ H : Finset V, weights d H * crossBase^H.card := by
    rw [← sum_compl (fun H => weights d H * crossBase^H.card)]
    simp_rw [weights_compl]
  calc
    _ ≤ ∑ H : Finset V, weights d H * (crossBase^H.card + crossBase^Hᶜ.card) := by
      refine sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
        ((layerFactor_exact heven H).trans ?_) (weights_nonneg _ _)
      obtain h|h := min_choice H.card Hᶜ.card
      · rw [h]
        exact le_add_of_nonneg_right (pow_nonneg crossBase_pos.le _)
      rw [h]
      exact le_add_of_nonneg_left (pow_nonneg crossBase_pos.le _)
    _ = 2 * ∑ H : Finset V, weights d H * crossBase^H.card := by
      simp only [mul_add,sum_add_distrib,hh,two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (holder_mass heven d) (by norm_num)

theorem one_le_Z (heven : Even (Fintype.card V)) (d : ℕ) : 1 ≤ Z V d := by
  rw [← weights_trace heven d]
  exact sum_le_sum fun H _ => mul_le_of_le_one_right (weights_nonneg _ _)
    (pow_le_one₀ (by norm_num) (by norm_num))

theorem log_mass_step (heven : Even (Fintype.card V)) (d : ℕ) :
    log (Z V (d+1)) ≤ (1-crossExponent) * log (Z V d) + log 2 := by
  have h : 0 < Z V d := zero_lt_one.trans_le (one_le_Z heven _)
  have hs := log_le_log (zero_lt_one.trans_le (one_le_Z heven _)) (exact_mass_step heven d)
  rwa [log_mul (by norm_num) (by positivity),log_rpow h,add_comm (log 2)] at hs

theorem log_mass_bound (heven : Even (Fintype.card V)) (d : ℕ) :
    log (Z V d) ≤ (1-crossExponent)^d * Fintype.card V * log (4/3) + log 2 / crossExponent := by
  obtain ⟨ha,hb⟩ := crossExponent_bounds
  induction d with
  | zero =>
    rw [Z_zero,log_pow,pow_zero,one_mul]
    exact le_add_of_nonneg_right (div_nonneg (log_pos (by norm_num)).le ha.le)
  | succ d ih =>
    refine (log_mass_step heven d).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hb.le)) le_rfl).trans_eq ?_
    rw [pow_succ]
    field_simp
    ring

/-- Uniform mass cap after the first interval. -/
def massCap : ℝ := exp (log (4/3) + log 2 / crossExponent)

theorem first_interval (heven : Even (Fintype.card V)) (hn : 2 ≤ Fintype.card V)
    {t : ℕ} (ht : log (Fintype.card V) / crossExponent ≤ (t:ℝ)) :
    Z V t ≤ massCap := by
  have hn₀ : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  obtain ⟨ha,hb⟩ := crossExponent_bounds
  have hz : 0 < Z V t := zero_lt_one.trans_le (one_le_Z heven t)
  have h : (1-crossExponent)^t * Fintype.card V ≤ 1 := by
    have he : 1-crossExponent ≤ exp (-crossExponent) := by
      linarith [add_one_le_exp (-crossExponent)]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hb.le) he t)
      hn₀.le).trans
    rw [← exp_nat_mul,← exp_log hn₀,← exp_add,exp_le_one_iff]
    rw [div_le_iff₀ ha] at ht
    linarith
  rw [massCap,← log_le_iff_le_exp hz]
  exact (log_mass_bound heven t).trans
    (add_le_add (mul_le_of_le_one_left (log_pos (by norm_num)).le h) le_rfl)

theorem second_interval (heven : Even (Fintype.card V)) {ε : ℝ} (hε : 0 < ε)
    {t s : ℕ} (ht : Z V t ≤ massCap)
    (hs : log (massCap / ε^2) / log (10/9) ≤ (s:ℝ)) :
    Z V (t+s) ≤ 2 + ε^2 := by
  have hc : 0 < massCap := exp_pos _
  have h : Z V (t+s) - 2 ≤ ε^2 := by
    refine (mass_final_interval heven t s).trans ?_
    refine (mul_le_mul_of_nonneg_left (by linarith : Z V t - 2 ≤ massCap)
      (by positivity)).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) hc.ne',log_pow,
      show (9/10:ℝ) = (10/9)⁻¹ by norm_num,log_inv]
    rw [div_le_iff₀ (log_pos (by norm_num)),log_div hc.ne' (by positivity)] at hs
    linarith
  linarith

/-- The two integer lengths in the proof of S8, without a loose common prefactor. -/
def sufficientDepth (n : ℕ) (ε : ℝ) : ℕ :=
  ⌈log n / crossExponent⌉₊ + ⌈log (massCap / ε^2) / log (10/9)⌉₊

theorem mass_sufficientDepth (heven : Even (Fintype.card V)) (hn : 2 ≤ Fintype.card V)
    {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : sufficientDepth (Fintype.card V) ε ≤ d) :
    0 < d ∧ Z V d ≤ 2 + ε^2 := by
  let t := ⌈log (Fintype.card V) / crossExponent⌉₊
  have ht : log (Fintype.card V) / crossExponent ≤ (t:ℝ) := Nat.le_ceil _
  have hn' : (1:ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V from hn)
  have ht₀ : 0 < t := by
    exact_mod_cast (div_pos (log_pos hn') crossExponent_bounds.1).trans_le ht
  change t + ⌈log (massCap / ε^2) / log (10/9)⌉₊ ≤ d at hd
  have hs : log (massCap / ε^2) / log (10/9) ≤ ((d-t : ℕ):ℝ) :=
    Nat.ceil_le.mp (by omega)
  constructor
  · omega
  have h := second_interval heven hε (first_interval heven hn ht) hs
  rwa [Nat.add_sub_of_le (show t ≤ d by omega)] at h

end
end Paper.AllToAll
