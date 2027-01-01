import Paper.DepthCountRates

/-!
# Pressure bounds from the actual walk counts in SM S11

This closes the six numerical pressure inputs of Paper.DepthNumbers
directly from the lattice walk definitions. The three contributions
are the cost per site, per boundary edge, and per turn respectively.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk

open Kernel Kernel.Cert Finset

theorem exp_theta_le {c : ℕ} (hc : Scheduled c) :
    Real.exp (-theta c) ≤ (wRat c:ℝ) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := rates_rat c hc
  have h := exp_neg_lt_cert (x := (c:ℚ)/1000) (q := wRat c) ⟨h₁,h₂,h₃⟩
  push_cast at h
  exact h.le

theorem ratio_upper {c : ℕ} (hc : Scheduled c) :
    ratio c ≤ (rRat c:ℝ) ∧ (rRat c:ℝ) < 1 := by
  constructor
  · unfold ratio rRat
    push_cast
    exact mul_le_mul_of_nonneg_left (exp_theta_le hc) (by norm_num)
  · exact_mod_cast (rates_rat c hc).2.2.2.1

private theorem rounded (w k m : ℕ) (hk : 0 < k) :
    ((w:ℝ)/unit)^m / k ≤ (↑(grid*w^m/(k*unit^m)+1):ℝ)/grid := by
  have hg : 0 < grid := by decide +kernel
  have hu : 0 < unit := by decide +kernel
  rw [div_pow,div_div, mul_comm ((unit:ℝ)^m),div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm ((w:ℝ)^m),mul_comm (_ : ℝ) ((k:ℝ)*(unit:ℝ)^m)]
  exact_mod_cast (Nat.lt_mul_div_succ (grid*w^m) (Nat.mul_pos hk (pow_pos hu m))).le

private theorem loop_coeff (c : ℕ) (hc : Scheduled c) (n : ℕ) (hn : 0 < n) :
    Real.exp (-theta c)^(2*n) / n ≤ (coeff c n:ℝ) / grid := by
  refine le_trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le (exp_theta_le hc) (2*n)) (Nat.cast_nonneg _)) ?_
  unfold wRat
  push_cast
  exact rounded (expNum c) n (2*n) hn

private theorem arc_coeff (c : ℕ) (hc : Scheduled c) (n : ℕ) :
    Real.exp (-theta c)^n ≤ (arcCoeff c n:ℝ) / grid := by
  refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le (exp_theta_le hc) n) ?_
  unfold wRat
  push_cast
  have hr := rounded (expNum c) 1 n (by decide)
  rw [Nat.cast_one,div_one,one_mul] at hr
  exact hr

private theorem sum_div {ι : Type*} (S : Finset ι) (f : ι → ℕ) (d : ℕ) :
    (↑(∑ i ∈ S, f i) : ℝ) / d = ∑ i ∈ S, (f i : ℝ) / d := by
  simp only [Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]

theorem finite_loops {c : ℕ} (hc : Scheduled c) :
    (∑ i ∈ range 52, (loopCount c (2*(i+1)) : ℝ)/(i+1) * Real.exp (-theta c)^(2*(i+1))) ≤
      (aggregate c:ℝ)/grid := by
  rw [← weighted_sum _ hc,sum_div]
  apply Finset.sum_le_sum
  intro i _
  have hu := mul_le_mul_of_nonneg_left (loop_coeff c hc (i+1) (Nat.succ_pos _))
    (Nat.cast_nonneg (α := ℝ) (loopCount c (2*(i+1))))
  rw [Nat.cast_add,Nat.cast_one] at hu
  rw [Nat.cast_mul,div_mul_eq_mul_div,mul_div_assoc,mul_comm (coeff _ _:ℝ),mul_div_assoc]
  exact hu

theorem finite_arcs {c : ℕ} (hc : Scheduled c) :
    (∑ i ∈ range 56, (maxArcCount c (i+1) : ℝ) * Real.exp (-theta c)^(i+1)) ≤
      (arcAggregate c:ℝ)/grid := by
  rw [← arc_sum _ hc,sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [Nat.cast_mul,mul_comm (arcCoeff _ _:ℝ),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (arc_coeff c hc _) (Nat.cast_nonneg _)

theorem c0_le {c : ℕ} (hc : Scheduled c) : c0 c ≤ (loopRat c:ℝ) := by
  obtain ⟨hle,hlt⟩ := ratio_upper hc
  have hp := ratio_pos c
  have hq := hp.trans_le hle
  have hs := pow_lt_one₀ hq.le hlt (by decide : (2:ℕ) ≠ 0)
  unfold c0 loopRat
  push_cast
  apply add_le_add (finite_loops hc)
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hp.le hle 106)
    (mul_pos (by norm_num) (sub_pos.mpr hs))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hp.le hle 2) _)
      (by norm_num))

theorem c1_le {c : ℕ} (hc : Scheduled c) : c1 c ≤ (arcRat c:ℝ) := by
  obtain ⟨hle,hlt⟩ := ratio_upper hc
  have hp := ratio_pos c
  have hq := hp.trans_le hle
  unfold c1 arcRat
  push_cast
  apply add_le_add (finite_arcs hc)
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hp.le hle 57)
    (mul_pos (by norm_num) (sub_pos.mpr hlt))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) (by norm_num))

theorem c2_le {c : ℕ} (hc : Scheduled c) : c2 c ≤ (turnRat c:ℝ) := by
  obtain ⟨hle,hlt⟩ := ratio_upper hc
  have hp := ratio_pos c
  have hq := hp.trans_le hle
  have hs := sub_pos.mpr hlt
  unfold c2 turnRat
  push_cast
  exact add_le_add
    (div_le_div₀ hq.le hle (pow_pos hs 2)
      (pow_le_pow_left₀ hs.le (sub_le_sub_left hle _) 2))
    (div_le_div₀ hq.le hle hs (sub_le_sub_left hle _))

/-- Both finite pressure inequalities in S11, for every schedule entry. -/
theorem pressure_bounds (c : ℕ) (hc : Scheduled c) :
    c1 c + 4*c2 c/1320 < 310741/1000000 ∧
    Real.log 2 + (487872000:ℝ)^2 * c0 c + 4*487872000*c1 c + 4*c2 c ≤
      (Paper.DepthNumbers.pressure ((c:ℚ)/1000) : ℝ) := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := rates_rat c hc
  constructor
  · have h := (Rat.cast_lt (K := ℝ)).mpr h₁
    push_cast at h
    linarith only [c1_le hc,c2_le hc,h]
  · refine le_trans ?_ ((Rat.cast_le (K := ℝ)).mpr h₂)
    unfold totalRat
    push_cast
    linarith only [log_two_upper,c0_le hc,c1_le hc,c2_le hc]

end Paper.DepthCount.Walk
