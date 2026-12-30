import Paper.AllToAllMass

/-! A concrete logarithmic depth threshold for the all-to-all model.
Natural logarithms are used throughout. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Finset FinalLayer Real
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ} {ε : ℝ}

theorem log_two_lower : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  norm_num at h
  linarith

theorem log_two_upper : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem depth_split {n : ℕ} (hn : 2 ≤ n) (hε : 0 < ε) (hε' : ε < 1/2)
    (hd : 1000 * log ((n : ℝ)/ε) ≤ d) :
    0 < d ∧ 40 * log n ≤ (↑(d/2) : ℝ) ∧
    10 * (41 - 2 * log ε) ≤ (↑(d - d/2) : ℝ) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have h₁ := log_two_lower.trans (log_le_log (by norm_num) hn')
  have h₂ := log_le_sub_one_of_pos hε
  rw [log_div hn₀.ne' hε.ne'] at hd
  have hg : (d : ℝ) ≤ 2 * (↑(d/2) : ℝ) + 1 := by
    exact_mod_cast (show d ≤ 2 * (d/2) + 1 by omega)
  have hs : (d : ℝ) ≤ 2 * (↑(d - d/2) : ℝ) := by
    exact_mod_cast (show d ≤ 2 * (d - d/2) by omega)
  exact ⟨by exact_mod_cast (show (0:ℝ) < d by linarith), by linarith, by linarith⟩

theorem mass_initial_interval (heven : Even (Fintype.card V)) (d : ℕ) :
    Z V d ≤ exp (exp (-(1/40 : ℝ)*d) * Fintype.card V + log 2 / (1/40)) := by
  have hi : Z V 0 ≤ exp (Fintype.card V) := by
    rw [Z_zero,← exp_log (by norm_num : (0:ℝ) < 4/3), ← exp_nat_mul]
    apply exp_le_exp.mpr
    exact mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)])
  exact collision_iterate (by norm_num) (by norm_num) (by positivity)
    (log_pos (by norm_num : (1:ℝ)<2)).le (Z V) d hi
    (fun j _ _ hj => mass_step heven j hj)

theorem mass_bounded (heven : Even (Fintype.card V)) (hn : 2 ≤ Fintype.card V)
    (hd : 40 * log (Fintype.card V) ≤ (d : ℝ)) :
    Z V d ≤ exp 41 := by
  apply (mass_initial_interval heven d).trans
  apply exp_le_exp.mpr
  have hn₀ : (0:ℝ) < Fintype.card V := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have hg : exp (-(1/40 : ℝ)*d) * Fintype.card V ≤ 1 := by
    calc
      _ = exp (-(1/40 : ℝ)*d + log (Fintype.card V)) := by
        rw [exp_add,exp_log hn₀]
      _ ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith [log_two_upper]

theorem mass_final_interval (heven : Even (Fintype.card V)) (d s : ℕ) :
    Z V (d+s) - 2 ≤ (9/10)^s * (Z V d - 2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.add_succ, pow_succ',mul_assoc]
    exact (mass_contraction heven (d+s)).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- The two decay intervals fit into d layers. The constant is intentionally
loose and independent of register size and target accuracy. -/
theorem mass_depth (heven : Even (Fintype.card V)) (hn : 2 ≤ Fintype.card V)
    (hε : 0 < ε) (hε' : ε < 1/2)
    (hd : 1000 * log ((Fintype.card V : ℝ)/ε) ≤ d) :
    Z V d ≤ 2 + ε^2 := by
  obtain ⟨_,hg,hs⟩ := depth_split hn hε hε' hd
  let g := d/2
  let s := d - d/2
  have h₁ : (9/10 : ℝ) ≤ exp (-1/10) := by linarith [add_one_le_exp (-1/10)]
  have hb : Z V g ≤ exp 41 := mass_bounded heven hn hg
  have h : Z V d - 2 ≤ ε^2 := by
    calc
      _ = Z V (g+s) - 2 := by rw [show g+s=d by unfold g s; omega]
      _ ≤ (9/10)^s * (Z V g - 2) := mass_final_interval heven _ _
      _ ≤ (9/10)^s * exp 41 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ exp (-1/10)^s * exp 41 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h₁ _) (exp_pos _).le
      _ = exp ((s:ℝ) * (-1/10) + 41) := by rw [← exp_nat_mul,← exp_add]
      _ ≤ exp (2 * log ε) := by
        apply exp_le_exp.mpr
        unfold s
        linarith
      _ = ε^2 := by rw [two_mul,exp_add,exp_log hε,sq]
  linarith

theorem fixed_threshold {k : ℕ} (hε : 0 < ε)
    (hk : 2 * (log (1/ε) / log 2) ≤ (k:ℝ)) :
    (1/2 : ℝ)^k ≤ ε^2 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  rw [one_div, log_inv, ← mul_div_assoc, div_le_iff₀ h₂] at hk
  calc
    _ = exp (-((k:ℝ) * log 2)) := by
      rw [exp_neg, exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),one_div,inv_pow]
    _ ≤ exp (2 * log ε) := exp_le_exp.mpr (by linarith)
    _ = ε^2 := by rw [two_mul,exp_add,exp_log hε,sq]

theorem depol_threshold {n : ℕ} {γ : ℝ} (hε : 0 < ε) (hγ : γ ≤ 1)
    (hr : 4 * log (1/ε) ≤ n * γ) :
    (1-γ/2)^n ≤ ε^2 := by
  rw [one_div,log_inv] at hr
  calc
    _ ≤ exp (-(γ/2)) ^ n := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(γ/2))]) _
    _ ≤ exp (2 * log ε) := by rw [← exp_nat_mul,exp_le_exp]; linarith
    _ = ε^2 := by rw [two_mul,exp_add,exp_log hε,sq]

end
end Paper.AllToAll
