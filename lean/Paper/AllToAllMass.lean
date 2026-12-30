import Paper.AllToAllSwap

/-! Expected swap mass of the genuine independent matching process. The trace and
complement identities are proved for each fixed schedule before averaging. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer Real
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V]

/-- Expected swap coefficient after d independent uniform matchings. -/
def weights (d : ℕ) (H : Finset V) : ℝ :=
  avg fun σ : Schedule V d => coeffs (edges σ) H

def Z (V : Type) [LinearOrder V] [Fintype V] (d : ℕ) : ℝ :=
  total (weights (V := V) d)

def layerFactor (H : Finset V) : ℝ :=
  avg fun M : Layer V => multiplier H M.val

theorem weights_nonneg (d : ℕ) (H : Finset V) : 0 ≤ weights d H :=
  avg_nonneg fun _ => coeffs_nonneg _ _

theorem weights_compl (d : ℕ) (H : Finset V) : weights d Hᶜ = weights d H :=
  avg_congr fun _ => coeffs_compl _ _

theorem linear_test (d : ℕ) (f : Finset V → ℝ) :
    (∑ H, weights d H * f H) =
      avg fun σ : Schedule V d => ∑ H, coeffs (edges σ) H * f H := by
  rw [avg_sum]
  exact sum_congr rfl fun H _ => (avg_mul_right _ _).symm

theorem Z_avg (V : Type) [LinearOrder V] [Fintype V] (d : ℕ) :
    Z V d = avg (fun σ : Schedule V d => total (coeffs (edges σ))) := by
  simp only [Z,total,weights,avg_sum]

theorem Z_zero (V : Type) [LinearOrder V] [Fintype V] :
    Z V 0 = (4/3 : ℝ)^Fintype.card V := by
  rw [Z_avg]
  simp_rw [edges_zero,total_initial]
  exact avg_const _

/-- Exact mass recurrence from the last fresh matching. -/
theorem Z_succ (V : Type) [LinearOrder V] [Fintype V] (d : ℕ) :
    Z V (d+1) = ∑ H : Finset V, weights d H * layerFactor H := by
  rw [Z_avg,avg_edges_succ d (fun es => total (coeffs es)),linear_test]
  apply avg_congr
  intro σ
  simp_rw [mass_one_layer]
  rw [avg_sum]
  exact sum_congr rfl fun H _ => avg_mul _ _

variable (heven : Even (Fintype.card V))
include heven

theorem weights_trace (d : ℕ) :
    (∑ H : Finset V, weights d H * (1/2 : ℝ)^H.card) = 1 := by
  letI := layer_nonempty heven
  rw [linear_test d (fun H : Finset V => (1/2 : ℝ)^H.card)]
  exact (avg_congr (fun σ : Schedule V d => coeffs_trace (edges σ) (proper_edges σ))).trans
    (avg_const _)

theorem weights_empty_le (d : ℕ) : weights d (∅ : Finset V) ≤ 1 := by
  have h := single_le_sum (s := univ) (f := fun H : Finset V =>
      weights d H * (1/2 : ℝ)^H.card)
    (fun H _ => mul_nonneg (weights_nonneg _ _) (by positivity)) (mem_univ ∅)
  simpa only [card_empty,pow_zero,mul_one,weights_trace heven] using h

theorem factor_decay (H : Finset V) :
    layerFactor H ≤ exp ((1/40 : ℝ) * (-(H.card : ℝ) * log 2)) +
      exp ((1/40 : ℝ) * (-(Hᶜ.card : ℝ) * log 2)) := by
  let k := min H.card Hᶜ.card
  let r := (k+1)/2
  have hc : layerFactor H ≤ (9/10 : ℝ)^r := layer_multiplier heven H
  have h₁ : (9/10 : ℝ) ≤ exp (-1/10) := by linarith [add_one_le_exp (-1/10)]
  have h₂ : (k : ℝ) ≤ 2*r := by
    exact_mod_cast (show k ≤ 2*r by unfold r; omega)
  have h₃ : (k : ℝ) * log 2 ≤ k := by
    apply mul_le_of_le_one_right (by positivity)
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc
    _ ≤ exp (-1/10) ^ r := hc.trans (pow_le_pow_left₀ (by norm_num) h₁ r)
    _ ≤ exp ((1/40 : ℝ) * (-(k : ℝ) * log 2)) := by
      rw [← exp_nat_mul,exp_le_exp]
      linarith
    _ ≤ _ := by
      rcases le_total H.card Hᶜ.card with h|h
      · rw [show k = H.card from min_eq_left h]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [show k = Hᶜ.card from min_eq_right h]
        exact le_add_of_nonneg_left (exp_pos _).le

theorem factor_polish (H : Finset V) :
    layerFactor H ≤ 9/10 + (if H = ∅ then 1/10 else 0) +
      (if H = univ then 1/10 else 0) := by
  refine (layer_multiplier heven H).trans ?_
  by_cases h : H = ∅
  · rw [h]
    simp only [card_empty, min_eq_left (Nat.zero_le _), if_true]
    split_ifs <;> norm_num
  by_cases h' : H = univ
  · rw [h']
    simp only [compl_univ,card_empty,min_eq_right (Nat.zero_le _),if_true]
    split_ifs <;> norm_num
  rw [if_neg h, if_neg h',add_zero,add_zero]
  have hl := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have hr : 0 < Hᶜ.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by simpa using h'))
  exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)


/-- Weighted interpolation using the trace constraint. In particular no
strict positivity or upper bound on the individual coefficients is needed. -/
theorem mass_tilt (d : ℕ) {x : ℝ} (hx : Z V d ≤ exp x) :
    (∑ H : Finset V, weights d H * exp ((1/40 : ℝ) * (-(H.card : ℝ) * log 2))) ≤
      exp ((1 - 1/40 : ℝ)*x) := by
  let a := (1/40 : ℝ)
  have ha : 0 ≤ a := by unfold a; norm_num
  have hb : a ≤ 1 := by unfold a; norm_num
  have hh (H : Finset V) : weights d H * exp (a * (-(H.card : ℝ) * log 2)) ≤
      exp (-(a*x)) * ((1-a) * weights d H +
        (a * exp x) * (weights d H * (1/2 : ℝ)^H.card)) := by
    have ht := tilt_bound (a := (1 : ℝ)) zero_le_one le_rfl ha hb
      (x + (-(H.card : ℝ) * log 2))
    have hp : exp (-(H.card : ℝ) * log 2) = (1/2 : ℝ)^H.card := by
      rw [neg_mul,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),one_div,inv_pow]
    have hl : exp (a * (-(H.card : ℝ) * log 2)) =
        exp (-(a*x)) * exp (a * (x + (-(H.card : ℝ) * log 2))) := by
      rw [← exp_add]; congr 1; ring
    rw [hl]
    simp only [one_mul,mul_one,exp_add x,hp] at ht
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
      (weights_nonneg d H))
    exact le_of_eq (by ring)
  apply le_trans (sum_le_sum (fun H _ => hh H))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, weights_trace heven, mul_one]
  have h : (1-a) * (∑ H : Finset V, weights d H) ≤ (1-a) * exp x :=
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (exp_pos _).le)
  rw [← add_mul,sub_add_cancel,one_mul,← exp_add]
  apply le_of_eq
  congr 1
  unfold a
  ring

/-- First interval of the decay argument. -/
theorem mass_step (d : ℕ) {x : ℝ} (hx : Z V d ≤ exp x) :
    Z V (d+1) ≤ exp ((1 - 1/40 : ℝ)*x + log 2) := by
  let f (H : Finset V) := exp ((1/40 : ℝ) * (-(H.card : ℝ) * log 2))
  have hh : (∑ H, weights d H * f Hᶜ) = ∑ H, weights d H * f H := by
    rw [← sum_compl (fun H => weights d H * f H)]
    simp_rw [weights_compl]
  rw [Z_succ]
  calc
    _ ≤ ∑ H, weights d H * (f H + f Hᶜ) :=
      sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (factor_decay heven H) (weights_nonneg _ _)
    _ = 2 * ∑ H, weights d H * f H := by simp_rw [mul_add]; rw [sum_add_distrib,hh,two_mul]
    _ ≤ _ := by
      rw [exp_add,exp_log (by norm_num : (0:ℝ) < 2), mul_comm _ (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (mass_tilt heven d hx) (by norm_num)

/-- Second interval. Only the two constant swap labels have zero cut size. -/
theorem mass_contraction (d : ℕ) : Z V (d+1) - 2 ≤ 9/10 * (Z V d - 2) := by
  have h := sum_le_sum (s := univ) fun H _ =>
    mul_le_mul_of_nonneg_left (factor_polish heven H) (weights_nonneg d H)
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_mul, Fintype.sum_ite_eq',
    ← Z_succ] at h
  have hu : weights d (univ : Finset V) = weights d (∅ : Finset V) := by
    simpa using weights_compl d (∅ : Finset V)
  change Z V (d+1) ≤ Z V d * (9 / 10) + _ + _ at h
  linarith [weights_empty_le heven d]

end
end Paper.AllToAll
