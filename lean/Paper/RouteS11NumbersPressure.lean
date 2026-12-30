import Paper.DepthProofReproduction

/-!
# Two-sided accuracy of the six rounded S11 pressures

The finite check computes an upper bound. To compare the printed roundings
with the analytic recursion we also need a lower bound. A common factor
on the script's Boltzmann weights works for all six temperatures. Raise
it to the largest finite length and check the three tails separately.
-/

set_option autoImplicit false

namespace Paper.DepthProof.Precision
open Real Finset Paper.DepthCount Paper.DepthCount.Walk Paper.DepthNumbers
noncomputable section

private def baseFactor : ℚ := 1 - 1/10^16
private def costFactor : ℚ := 1 - 1/10^13
private def smallRatio (c : ℕ) : ℚ := 214/100 * (baseFactor * weight c)

private theorem weight_check {c : ℕ} (hc : Scheduled c) :
    let v := -((c:ℚ)/1000)/2
    (-1) ≤ v ∧ 0 ≤ expLower v ∧ 0 < weight c ∧
      baseFactor * weight c ≤ expLower v ^ 2 ∧ 1 ≤ pressure ((c:ℚ)/1000) := by
  simp only [Scheduled,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem tails_check {c : ℕ} (hc : Scheduled c) :
    let r := 214/100 * weight c
    let u := smallRatio c
    costFactor * loopTail r ≤ loopTail u ∧
    costFactor * arcTail r ≤ arcTail u ∧
    costFactor * turnCost r ≤ u/(1-u)^2 + u/(1-u) := by
  simp only [Scheduled,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem base_bounds {c : ℕ} (hc : Scheduled c) :
    0 < (weight c:ℝ) ∧ (baseFactor:ℝ) * weight c ≤ exp (-theta c) := by
  obtain ⟨hv,hl,hw,hv',_⟩ := weight_check hc
  have h := (Rat.cast_le (K := ℝ)).mpr hv'
  rw [Rat.cast_pow] at h
  replace h := h.trans (pow_le_pow_left₀ (Rat.cast_nonneg.mpr hl) (expLower_le hv) 2)
  push_cast at h
  rw [sq,← exp_add,show -((c:ℝ) / 1000) / 2 + -((c:ℝ) / 1000) / 2 = -theta c by
    unfold theta; ring] at h
  exact ⟨Rat.cast_pos.mpr hw,h⟩

private theorem powers {c m : ℕ} (hc : Scheduled c) (hm : m ≤ 104) :
    (costFactor:ℝ) * (weight c:ℝ)^m ≤ exp (-theta c)^m := by
  have hb : 0 < (baseFactor:ℝ) := by norm_num [baseFactor]
  have hc' : (costFactor:ℝ) ≤ (baseFactor:ℝ)^104 := by
    exact_mod_cast (show costFactor ≤ baseFactor^104 by decide +kernel)
  obtain ⟨hw,h⟩ := base_bounds hc
  refine le_trans ?_ (pow_le_pow_left₀ (mul_pos hb hw).le h m)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (hc'.trans (pow_le_pow_of_le_one hb.le (by norm_num [baseFactor]) hm)) (by positivity)

private theorem tails {c : ℕ} (hc : Scheduled c) :
    let r := 214/100 * weight c
    (costFactor:ℝ) * loopTail r ≤ ratio c ^ 106 / (53 * (1 - ratio c ^ 2)) ∧
    (costFactor:ℝ) * arcTail r ≤ ratio c ^ 57 / (2 * (1 - ratio c)) ∧
    (costFactor:ℝ) * turnCost r ≤ c2 c := by
  have hlo : (0:ℝ) ≤ smallRatio c := by
    have := (base_bounds hc).1
    have hb : 0 < (baseFactor:ℝ) := by norm_num [baseFactor]
    unfold smallRatio
    push_cast
    positivity
  have hle : (smallRatio c:ℝ) ≤ ratio c := by
    unfold smallRatio ratio
    push_cast
    exact mul_le_mul_of_nonneg_left (base_bounds hc).2 (by norm_num)
  obtain ⟨h₀,h₁,h₂⟩ := tails_check hc
  have hp := ratio_pos c
  have hq := ratio_lt_one hc
  have hs := sub_pos.mpr hq
  have ht := sub_pos.mpr (pow_lt_one₀ hp.le hq (by decide : (2:ℕ) ≠ 0))
  have hd := sub_le_sub_left hle (1:ℝ)
  dsimp only
  rw [← Rat.cast_mul,← Rat.cast_mul,← Rat.cast_mul]
  refine ⟨((Rat.cast_le (K := ℝ)).mpr h₀).trans ?_,
    ((Rat.cast_le (K := ℝ)).mpr h₁).trans ?_, ((Rat.cast_le (K := ℝ)).mpr h₂).trans ?_⟩
  · unfold loopTail
    push_cast
    rw [← sq]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hlo hle 106)
      (mul_pos (by norm_num) ht)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hlo hle 2) _)
        (by norm_num))
  · unfold arcTail
    push_cast
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hlo hle 57)
      (mul_pos (by norm_num) hs) (mul_le_mul_of_nonneg_left hd (by norm_num))
  · push_cast
    exact add_le_add (div_le_div₀ hp.le hle (pow_pos hs 2) (pow_le_pow_left₀ hs.le hd 2))
      (div_le_div₀ hp.le hle hs hd)

private theorem finite_parts {c : ℕ} (hc : Scheduled c) :
    (costFactor:ℝ) * loops c (weight c) ≤
      ∑ i ∈ range 52, (loopCount c (2*(i+1)):ℝ)/(i+1) * exp (-theta c)^(2*(i+1)) ∧
    (costFactor:ℝ) * arcs c (weight c) ≤
      ∑ i ∈ range 56, (maxArcCount c (i+1):ℝ) * exp (-theta c)^(i+1) := by
  unfold loops arcs
  push_cast
  constructor
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hp := powers hc (m := 2*(i+1)) (by have := mem_range.mp hi; omega)
    apply le_trans _ (mul_le_mul_of_nonneg_left hp
      (show 0 ≤ (loopCount c (2*(i+1)):ℝ)/(i+1) by positivity))
    exact le_of_eq (by ring)
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (powers hc (by have := mem_range.mp hi; omega))
      (Nat.cast_nonneg _)

private theorem log_part : (costFactor:ℝ) * upper 2 ≤ log 2 := by
  have h : costFactor * upper 2 ≤ series 2 := by decide +kernel
  have hl := (series_bounds (t := 2) (by norm_num)).1
  rw [← Rat.cast_mul]
  exact ((Rat.cast_le (K := ℝ)).mpr h).trans (by simpa using hl)

private def raw (c : ℕ) : ℚ :=
  let r := 214/100 * weight c
  upper 2 + 487872000^2 * (loops c (weight c) + loopTail r) +
    4*487872000 * (arcs c (weight c) + arcTail r) + 4*turnCost r

private theorem raw_lower {c : ℕ} (hc : Scheduled c) :
    (costFactor:ℝ) * raw c ≤ pressureCost c := by
  obtain ⟨h₀,h₁,h₂⟩ := tails hc
  obtain ⟨hl,ha⟩ := finite_parts hc
  unfold raw pressureCost c0 c1
  dsimp only
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  linarith only [h₀,h₁,h₂,hl,ha,log_part]

/-- Each rounded pressure exceeds the analytic one by less than one
trillionth of the rounded value, including the final 19-place ceiling. -/
theorem pressure_interval {c : ℕ} (hc : Scheduled c) :
    let q := (pressure ((c:ℚ)/1000):ℝ)
    (1 - 1/10^12) * q < pressureCost c ∧ pressureCost c ≤ q := by
  intro q
  have he : roundHi 19 (raw c) = pressure ((c:ℚ)/1000) := by
    rw [← script_exact hc,scriptPressure,weight_eq c hc]
    rfl
  have h₁ := (round_bounds 19 (raw c)).2
  rw [he] at h₁
  have hr : q < (raw c:ℝ) + 1/10^19 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr h₁
    push_cast at h
    exact h
  have hp : 1 ≤ q := by
    unfold q
    exact_mod_cast (weight_check hc).2.2.2.2
  have h := raw_lower hc
  unfold costFactor at h
  push_cast at h
  exact ⟨by linarith only [h,hr,hp], (pressure_bounds c hc).2⟩

end
end Paper.DepthProof.Precision
