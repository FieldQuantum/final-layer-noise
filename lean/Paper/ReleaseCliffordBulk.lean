import Paper.NewResourcesCosts

/-!
# SM S11, Figure 4a. Parity averaging in the bulk FLOP model

Both comparisons below charge two updates of eight real FLOPs per
dense entry. They use the H0,H1,V0,V1 schedule of the numerical cuts.
For fractional windows we interpolate each parity's cut width between
the measured endpoints before exponentiating it. There is no assumption
that an implemented sampler has this operation count.
-/
set_option autoImplicit false

namespace Paper.ReleaseClifford.Bulk

open Paper.Empirical.Cuts Paper.Empirical.Fit Paper.ReviewIterate.Windows
open Paper.RouteStatistics
noncomputable section

/-- Cost model for a fixed bulk exponent. -/
def dense (n : ℕ) (x : ℝ) : ℝ := 16 * (n : ℝ) * (2 : ℝ)^x

/-- Consecutive target rows have equal weight. The geometric proxy
underestimates the arithmetic model strictly iff the exponents differ. -/
theorem geometric {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    let G := dense n ((x + y) / 2)
    let A := (dense n x + dense n y) / 2
    G = Real.sqrt (dense n x * dense n y) ∧ G ≤ A ∧ (G < A ↔ x ≠ y) := by
  intro G A
  have hp (a : ℝ) : 0 < dense n a := by unfold dense; positivity
  have hm : StrictMono (dense n) := fun _ _ h =>
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h) (by positivity)
  have hG : 0 < G := hp _
  have hA : 0 < A := half_pos (add_pos (hp _) (hp _))
  have hs : G ^ 2 = dense n x * dense n y := by
    unfold G dense
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show (x + y) / 2 * ((2:ℕ):ℝ) = x + y by push_cast; ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    ring
  refine ⟨by rw [← hs, Real.sqrt_sq hG.le], ?_, ?_⟩
  · apply (sq_le_sq₀ hG.le hA.le).mp
    unfold A
    nlinarith only [hs, sq_nonneg (dense n x - dense n y)]
  · constructor
    · intro h he
      have he' : G = A := by simp [G,A,he,← two_mul]
      exact h.ne he'
    · intro h
      apply (sq_lt_sq₀ hG.le hA.le).mp
      unfold A
      nlinarith only [hs, sq_pos_of_ne_zero (sub_ne_zero.mpr (hm.injective.ne h))]

/-- The two strip sizes in the plot use depths six and four respectively. -/
def layers (n : ℕ) : List Bool := if n = 192 then [false,true] else [true]

def rowExponent (n L r u v : ℕ) (y₀ y₁ target : ℝ) : ℝ :=
  interpolate (width L r u (layers n)) (width L r v (layers n)) y₀ y₁ target

/-- The result applies to both plotted strips and permits arbitrary
bracketing widths and scores. Taking u = v recovers integer windows. -/
theorem interpolated {n L r u v : ℕ} (hn : n = 96 ∨ n = 192)
    (hu : u + 1 ≤ r) (hv : v + 1 ≤ r) (hr : r + 4 ≤ L) (y₀ y₁ target : ℝ) :
    let x := rowExponent n L r u v y₀ y₁ target
    let y := rowExponent n L (r+1) u v y₀ y₁ target
    let G := work n (interpolate u v y₀ y₁ target)
    let A := (dense n x + dense n y) / 2
    G = Real.sqrt (dense n x * dense n y) ∧ G ≤ A ∧ (G < A ↔ x ≠ y) := by
  intro x y G A
  have h : (x+y)/2 = interpolate (parityMean L r u (layers n))
      (parityMean L r v (layers n)) y₀ y₁ target := by
    unfold x y rowExponent parityMean interpolate
    push_cast
    ring
  have he : G = dense n ((x+y)/2) := by
    rw [h]
    unfold G work dense layers
    split
    · rw [parity_interpolate_six hu hv hr]
    · rw [parity_interpolate_four hu hv hr]
  rw [he]
  exact geometric (by omega : 0 < n) x y

/-- In depth six, integer windows of even width have equal exponents.
For odd widths the two exponents differ from the mean by four binary legs. -/
theorem six_pair {L r w : ℕ} (hw : w + 1 ≤ r) (hr : r + 4 ≤ L) (he : r % 2 = 0) :
    width L r w [false,true] + 4 * (w % 2) = 20 + 8*w ∧
    width L (r+1) w [false,true] = 20 + 8*w + 4 * (w % 2) := by
  have h : width L r w [false,true] + 4 * (w % 2) = 20 + 8*w := by
    rw [width_eq (by omega) (by omega)]
    have hf (s : Span) : spanBefore L false s = s := rfl
    simp only [sumRows,hf,add_zero]
    rw [pair_span (s := ⟨r-w,r⟩) (by dsimp; omega)]
    simp only [Span.size]
    omega
  exact ⟨h, by have := width_sum_six hw hr; omega⟩

/-- The same two bracketing measurements as the archived centre curve.
Rows 8 and 9 of the 24 by 8 strip lie strictly inside the bulk. -/
def exampleExponent (k r : ℕ) : ℝ :=
  let t := exampleTrial k
  let a := t.left .center
  let b := t.right .center
  rowExponent 192 24 r a.w b.w (score .center a) (score .center b) t.goal

def arithmeticAt (k : ℕ) : ℝ :=
  (dense 192 (exampleExponent k 8) + dense 192 (exampleExponent k 9)) / 2

private theorem example_widths :
    width 24 8 3 (layers 192) = 40 ∧ width 24 9 3 (layers 192) = 48 ∧
    width 24 8 4 (layers 192) = 52 ∧ width 24 9 4 (layers 192) = 52 ∧
    width 24 8 6 (layers 192) = 68 ∧ width 24 9 6 (layers 192) = 68 := by
  have h (w : ℕ) (hw : w + 1 ≤ 8) :=
    six_pair hw (by decide : 8 + 4 ≤ 24) (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  have h₆ := h 6 (by decide)
  norm_num at h₃ h₄ h₆
  simp only [layers,ite_true]
  omega

/-- For k = 4 the bracketing widths are 4 and 6. Both have zero parity gap. -/
theorem four_arithmetic : arithmeticAt 4 = costAt 4 .center := by
  have h₀ : (exampleTrial 4).idx .center ≠ 0 := by decide +kernel
  have hu : ((exampleTrial 4).left .center).w = 4 := by decide +kernel
  have hv : ((exampleTrial 4).right .center).w = 6 := by decide +kernel
  obtain ⟨_,_,ha,hb,hc,hd⟩ := example_widths
  have he : exampleExponent 4 8 = 20 + 8 * (exampleTrial 4).width .center ∧
      exampleExponent 4 9 = 20 + 8 * (exampleTrial 4).width .center := by
    simp only [exampleExponent,rowExponent,Trial.width,if_neg h₀,hu,hv,ha,hb,hc,hd,
      interpolate,Nat.cast_ofNat]
    constructor <;> ring
  rw [arithmeticAt,he.1,he.2,costAt,work,if_pos rfl,dense]
  ring

private theorem eight_exponents :
    let w := (exampleTrial 8).width .center
    exampleExponent 8 8 = 20 + 8*w - 4*(4-w) ∧
      exampleExponent 8 9 = 20 + 8*w + 4*(4-w) := by
  have h₀ : (exampleTrial 8).idx .center ≠ 0 := by decide +kernel
  have hu : ((exampleTrial 8).left .center).w = 3 := by decide +kernel
  have hv : ((exampleTrial 8).right .center).w = 4 := by decide +kernel
  obtain ⟨ha,hb,hc,hd,_⟩ := example_widths
  simp only [exampleExponent,rowExponent,Trial.width,if_neg h₀,hu,hv,ha,hb,hc,hd,
    interpolate,Nat.cast_ofNat]
  constructor <;> ring

private theorem eight_factor :
    let z := (2 : ℝ) ^ (4 * (4 - (exampleTrial 8).width .center))
    10 < z ∧ z < 11 := by
  intro z
  obtain ⟨hl,hu⟩ := abs_lt.mp NewResources.eight.1
  have hz : 0 < z := by unfold z; positivity
  constructor
  · apply (pow_lt_pow_iff_left₀ (by norm_num) hz.le (by decide : (3:ℕ) ≠ 0)).mp
    unfold z
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    refine lt_of_lt_of_le (b := (2:ℝ)^((10:ℕ):ℝ)) ?_
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    · rw [Real.rpow_natCast]
      norm_num
    · push_cast
      linarith only [hu]
  · apply (pow_lt_pow_iff_left₀ hz.le (by norm_num) (by decide : (7:ℕ) ≠ 0)).mp
    unfold z
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    refine lt_of_le_of_lt (b := (2:ℝ)^((24:ℕ):ℝ))
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) ?_
    · push_cast
      linarith only [hl]
    · rw [Real.rpow_natCast]
      norm_num

private theorem eight_pos : 0 < costAt 8 .center := by
  unfold costAt work
  positivity

/-- For k = 8 the window is strictly between 3 and 4. Using the arithmetic
average of the two modelled costs multiplies the plotted value by over five. -/
theorem eight_arithmetic :
    5 * costAt 8 .center < arithmeticAt 8 ∧ arithmeticAt 8 < 5.55 * costAt 8 .center := by
  let w := (exampleTrial 8).width .center
  let z := (2 : ℝ) ^ (4 * (4 - w))
  obtain ⟨hx,hy⟩ := eight_exponents
  have ha : arithmeticAt 8 = ((1 / z + z) / 2) * costAt 8 .center := by
    rw [arithmeticAt,hx,hy,dense,dense,Real.rpow_sub (by norm_num : (0:ℝ) < 2),
      Real.rpow_add (by norm_num : (0:ℝ) < 2) (20+8*w) (4*(4-w)),costAt,work,if_pos rfl]
    unfold z w
    ring
  have h : 10 < z ∧ z < 11 := eight_factor
  have hz := lt_trans (by norm_num : (0:ℝ) < 10) h.1
  have h₁ : 1 / z < (1:ℝ) / 10 := one_div_lt_one_div_of_lt (by norm_num) h.1
  have h₂ : 0 < 1 / z := by positivity
  rw [ha]
  exact ⟨mul_lt_mul_of_pos_right (by linarith only [h.1,h₂]) eight_pos,
    mul_lt_mul_of_pos_right (by linarith only [h.2,h₁]) eight_pos⟩

/-- The two model ratios at fixed local target 0.05. Neither is a
statement about elapsed time or a lower bound on the cost of sampling. -/
theorem arithmetic_ratio :
    let G := costAt 4 .center / costAt 8 .center
    let A := arithmeticAt 4 / arithmeticAt 8
    (82000 < G ∧ G < 85000) ∧ (14000 < A ∧ A < 17000) := by
  refine ⟨example_ratio, ?_⟩
  obtain ⟨hg,hu⟩ := example_ratio
  obtain ⟨ha,hb⟩ := eight_arithmetic
  have h : 0 < arithmeticAt 8 := lt_trans (mul_pos (by norm_num) eight_pos) ha
  rw [lt_div_iff₀ eight_pos] at hg
  rw [div_lt_iff₀ eight_pos] at hu
  rw [four_arithmetic,lt_div_iff₀ h,div_lt_iff₀ h]
  constructor <;> linarith only [hg,hu,ha,hb,eight_pos]

end
end Paper.ReleaseClifford.Bulk
