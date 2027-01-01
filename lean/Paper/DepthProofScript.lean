import Paper.DepthProofWeights

/-!
# Rounding the full finite contour expression

The loop contribution is enclosed by rounding each nonnegative
coefficient down at scale 10^100. The 120-bit bound for every length
gives the opposite side of the interval. Both endpoints have the
same 19-place ceiling.
-/
set_option autoImplicit false

namespace Paper.DepthProof.Precision
open Paper.DepthCount Paper.DepthCount.Kernel Paper.DepthCount.Kernel.Cert
open Paper.DepthCount.Walk Finset
noncomputable section

def weightedProbe (c : Nat) (s : Probe) : Nat :=
  accum (fun i => floorWeight c (i+1) * (s.a*s.b)^(52-(i+1)) *
    loopAt s.a s.b (i+1) c) 52

def rows (l : List Probe) : List Int :=
  codes.map fun c => (l.map fun s => ((s.pos : Int)-s.neg) * weightedProbe c s).sum

private theorem floor_bound (c n : ℕ) (hn : 0 < n) :
    (floorWeight c n:ℚ) ≤ grid * (weight c^(2*n)/n) ∧
      grid * (weight c^(2*n)/n) ≤ (floorWeight c n:ℚ)+1 := by
  have hu : 0 < n * (10^19)^(2*n) := by positivity
  have h₁ : (floorWeight c n:ℚ)*(n*(10^19)^(2*n)) ≤ grid * (expDigits c:ℚ)^(2*n) := by
    exact_mod_cast Nat.div_mul_le_self (grid*expDigits c^(2*n)) (n*(10^19)^(2*n))
  have h₂ : grid * (expDigits c:ℚ)^(2*n) ≤ (n*(10^19)^(2*n))*((floorWeight c n:ℚ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ (grid*expDigits c^(2*n)) hu).le
  rw [weight,div_pow,div_div,← mul_div_assoc,mul_comm (((10:ℚ)^19)^(2*n)) (n:ℚ),
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),mul_comm (_+1:ℚ)]
  exact ⟨h₁,h₂⟩

private theorem loop_bound (c n : ℕ) (hn : 0 < n) (hn' : n ≤ 52) :
    ↑(floorWeight c n * loopCount c (2*n)) ≤
      (grid:ℚ) * (loopCount c (2*n)*(weight c ^ (2*n) / n)) ∧
    (grid:ℚ) * (loopCount c (2*n)*(weight c ^ (2*n) / n)) ≤
      ↑(floorWeight c n * loopCount c (2*n)) + 2^120 := by
  have hl : loopCount c (2*n) < 2^120 :=
    Digits.word_bound (P := horizontal) (m := 2*n) (by omega) fun _ hw =>
      List.mem_toFinset.mpr (mem_loopSet.mp hw).1
  have hr : (loopCount c (2*n):ℚ) ≤ 2^120 := by exact_mod_cast hl.le
  obtain ⟨h₁,h₂⟩ := floor_bound c n hn
  rw [Nat.cast_mul,mul_comm (loopCount c (2*n):ℚ),← mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _),?_⟩
  apply (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)).trans
  rw [add_mul,one_mul]
  exact add_le_add le_rfl hr

theorem loops_interval (c : ℕ)
    (h : (∑ i ∈ range 52, floorWeight c (i+1)*loopCount c (2*(i+1))) = totalFloor c) :
    low c ≤ loops c (weight c) ∧ loops c (weight c) ≤ high c := by
  have hg : (0:ℚ) < grid := by exact_mod_cast (show 0 < grid by decide +kernel)
  rw [low,high,← h,div_le_iff₀ hg,le_div_iff₀ hg,loops,Nat.cast_sum,
    mul_comm _ (grid:ℚ),mul_sum]
  have hb (i) (hi : i ∈ range 52) := loop_bound c (i+1) (Nat.succ_pos i)
    (mem_range.mp hi)
  refine ⟨sum_le_sum fun i hi => ?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using (hb i hi).1
  have hu := sum_le_sum fun i hi => (hb i hi).2
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hu
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hu

private theorem pressure_mono (c : ℕ) : Monotone fun v => roundHi 19 (pressureAt c v) := by
  intro v w h
  have he : pressureAt c v ≤ pressureAt c w := by
    unfold pressureAt
    exact add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by positivity))) le_rfl) le_rfl
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (Int.ceil_mono
    (mul_le_mul_of_nonneg_right he (by positivity)))) (by positivity)

theorem pressure_of_floor (c : ℕ) (hc : Scheduled c)
    (h : (∑ i ∈ range 52, floorWeight c (i+1)*loopCount c (2*(i+1))) = totalFloor c) :
    scriptPressure c = Paper.DepthNumbers.pressure ((c:ℚ)/1000) := by
  have he : scriptPressure c = roundHi 19 (pressureAt c (loops c (weight c))) := by
    unfold scriptPressure pressureAt
    rw [weight_eq c hc,arcTerms_eq c hc]
  obtain ⟨_,_,ha,hb⟩ := pressure_round c hc
  obtain ⟨hl,hu⟩ := loops_interval c h
  rw [he]
  exact le_antisymm ((pressure_mono c hu).trans_eq hb) (ha.symm.trans_le (pressure_mono c hl))


private theorem linear_sum_weight (c : ℕ) :
    linear (weightedProbe c) = (denominator:ℤ) *
      (∑ i ∈ range 52, floorWeight c (i+1)*loopCount c (2*(i+1)) : ℕ) := by
  let f (i : ℕ) (s : Probe) :=
    (s.a*s.b)^(52-(i+1)) * loopAt s.a s.b (i+1) c
  have he : linear (weightedProbe c) =
      ∑ i ∈ range 52, (floorWeight c (i+1):ℤ) * linear (f i) := by
    unfold linear weightedProbe
    simp_rw [Pack.accum_eq,Nat.cast_sum]
    induction probes with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons,List.sum_cons,ih,Finset.mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [List.map_cons,List.sum_cons,mul_add]
      congr 1
      unfold f
      push_cast
      ring
  rw [he,Nat.cast_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  unfold f
  rw [project_count _ _ (mem_range.mp hi),Nat.cast_mul]
  ring

def column (c : ℕ) (Y : List (List ℤ)) : ℤ :=
  (Y.map fun v => (v[codes.idxOf c]?).getD 0).sum

theorem column_eq {c : ℕ} (hc : Scheduled c) (l : List (List Probe))
    (hl : l.flatten = probes) :
    column c (l.map rows) = linear (weightedProbe c) := by
  have h : c ∈ codes := hc
  rw [column,List.map_map,linear,← hl,List.map_flatten,List.sum_flatten,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [Function.comp_apply,rows,List.getElem?_map,List.getElem?_idxOf h]
  rfl

theorem pressure_of_table {c : ℕ} (hc : Scheduled c) (l : List (List Probe))
    (hl : l.flatten = probes) (ht : column c (l.map rows) = (denominator:ℤ) * totalFloor c) :
    scriptPressure c = Paper.DepthNumbers.pressure ((c:ℚ)/1000) := by
  rw [column_eq hc l hl,linear_sum_weight] at ht
  exact pressure_of_floor c hc (Nat.cast_injective (R := ℤ)
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr denominator_pos.ne') ht))

end
end Paper.DepthProof.Precision
