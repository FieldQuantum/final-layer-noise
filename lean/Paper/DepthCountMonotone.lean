import Paper.DepthCountPrecision

/-!
# Dependence of the contour pressure on the parameter

These estimates apply directly to the sums over walks. Both the admissible
sets and the Boltzmann weights shrink when the parameter increases, and
the geometric remainder is strictly decreasing.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk

theorem cut_mono {c d : ℕ} (h : c ≤ d) (m : ℕ) : Kernel.cut c m ≤ Kernel.cut d m :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

theorem loops_antitone {c d : ℕ} (h : c ≤ d) (m : ℕ) :
    loopCount d m ≤ loopCount c m := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hp,hx,hy,ha⟩ := mem_loopSet.mp hw
  exact mem_loopSet.mpr ⟨hp,hx,hy,lt_of_le_of_lt (Int.ofNat_le.mpr (cut_mono h m)) ha⟩

theorem arcs_antitone {c d : ℕ} (h : c ≤ d) (m : ℕ) :
    maxArcCount d m ≤ maxArcCount c m := by
  have aux (P : Mode) : arcCount P d m ≤ arcCount P c m := by
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hp,hy,ht,ha⟩ := mem_arcSet.mp hw
    exact mem_arcSet.mpr ⟨hp,hy,ht,lt_of_le_of_lt (Int.ofNat_le.mpr (cut_mono h m)) ha⟩
  exact max_le_max (max_le_max (aux _) (aux _)) (max_le_max (aux _) (aux _))

theorem activity_strictAnti : StrictAnti fun c => Real.exp (-theta c) := by
  intro c d h
  exact Real.exp_lt_exp.mpr (neg_lt_neg (div_lt_div_of_pos_right
    (Nat.cast_lt.mpr h) (by norm_num : (0:ℝ) < 1000)))

theorem ratio_strictAnti : StrictAnti ratio := by
  intro c d h
  exact mul_lt_mul_of_pos_left (activity_strictAnti h) (by norm_num : (0:ℝ) < 214/100)

private theorem lt_unit {c : ℕ} (h : 867 ≤ c) : ratio c < 1 :=
  (ratio_strictAnti.antitone h).trans_lt (ratio_lt_one (by decide : Scheduled 867))

theorem c0_antitone {c d : ℕ} (hc : 867 ≤ c) (h : c ≤ d) : c0 d ≤ c0 c := by
  have hp := ratio_pos d
  have hq := ratio_pos c
  have hle := ratio_strictAnti.antitone h
  have ht := pow_lt_one₀ hq.le (lt_unit hc) (by decide : (2:ℕ) ≠ 0)
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (loops_antitone h _)) (by positivity)
    · exact pow_le_pow_left₀ (Real.exp_pos _).le (activity_strictAnti.antitone h) _
    · positivity
    · positivity
  · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hp.le hle 106)
      (mul_pos (by norm_num) (sub_pos.mpr ht))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hp.le hle 2) _)
        (by norm_num))

theorem c1_antitone {c d : ℕ} (hc : 867 ≤ c) (h : c ≤ d) : c1 d ≤ c1 c := by
  have hp := ratio_pos d
  have hq := ratio_pos c
  have hle := ratio_strictAnti.antitone h
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul (Nat.cast_le.mpr (arcs_antitone h _))
      (pow_le_pow_left₀ (Real.exp_pos _).le (activity_strictAnti.antitone h) _)
      (by positivity) (by positivity)
  · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hp.le hle 57)
      (mul_pos (by norm_num) (sub_pos.mpr (lt_unit hc)))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hle _) (by norm_num))

theorem c2_strictAnti {c d : ℕ} (hc : 867 ≤ c) (h : c < d) : c2 d < c2 c := by
  have hq := ratio_pos c
  have hlt := ratio_strictAnti h
  have hs := sub_pos.mpr (lt_unit hc)
  apply add_lt_add_of_le_of_lt
  · exact div_le_div₀ hq.le hlt.le (pow_pos hs 2)
      (pow_le_pow_left₀ hs.le (sub_le_sub_left hlt.le _) 2)
  · exact lt_of_lt_of_le (div_lt_div_of_pos_right hlt
      (sub_pos.mpr (lt_unit (hc.trans h.le))))
      (div_le_div₀ hq.le le_rfl hs (sub_le_sub_left hlt.le _))

theorem pressureCost_strictAnti {c d : ℕ} (hc : 867 ≤ c) (h : c < d) :
    pressureCost d < pressureCost c := by
  unfold pressureCost
  linarith only [c0_antitone hc h.le,c1_antitone hc h.le,c2_strictAnti hc h]

theorem initial_above : pressureCost 867 < 361/1000*(487872000:ℝ)^2 := by
  linarith only [endpoints.1]

end Paper.DepthCount.Walk
