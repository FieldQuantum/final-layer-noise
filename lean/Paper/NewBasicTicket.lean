import Paper.OracleInputBoot

/-!
# Upward rounding of an auxiliary replacement count

A is a nonnegative integer supplied with the algorithm. Use the same
binary denominator as the mask sampler. Its ticket count is the least
integer reaching the prescribed mean, clipped to the available tickets.
All word operations, including computing the power of two, are charged.
-/

set_option autoImplicit false
namespace Paper.NewBasicTicket
open Paper.OracleInput Paper.TensorCost Paper.CycleColumns

variable {A n M : ℕ}

/-- The public word width is obtained from the two input lengths and
the fixed integer target. The setup allowance includes forming the width. -/
def width (A n M : ℕ) := A + (frame n).1 + (frame M).1 + 10

/-- Compute both the number of successful draws and the total number.
The padded bit charge is independent of subsequent random choices. -/
def code (w A n M : ℕ) : (ℕ × ℕ) × ℕ :=
  let v := Bit.mul w n M
  let j := logScan w v.1
  let b := Bit.add w j.1 5
  let t := Bit.shl w 1 b.1
  let a := Bit.mul w A t.1
  let y := Bit.add w a.1 n
  let f := Bit.sub w y.1 1
  let q := Bit.div w f.1 n
  let r := Bit.min w t.1 q.1
  ((r.1,t.1), v.2 + j.2 + b.2 + t.2 + a.2 + y.2 + f.2 + q.2 + r.2)

def ticket (A n M : ℕ) : ℕ × ℕ :=
  let w := width A n M
  let u := code w A n M
  (u.1.1, (frame n).2 + (frame M).2 + 16 * opCost w + u.2)

def g (A n M : ℕ) := (ticket A n M).1

noncomputable def p (A n M : ℕ) : ℝ :=
  (g A n M : ℝ) / (2 : ℝ) ^ bits n M

private theorem size_bound (n M : ℕ) :
    bits n M ≤ n.log2 + M.log2 + 6 := by
  by_cases hx : n * M = 0
  · simp [bits,scale,hx]
  have h : n * M < 2 ^ (n.log2 + 1 + (M.log2 + 1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self Nat.lt_log2_self
  have hk := (Nat.log2_lt hx).mpr h
  unfold bits scale
  omega

private theorem fits (A n M : ℕ) :
    let w := width A n M
    let t := 2 ^ bits n M
    5 < w ∧ n < 2^w ∧ M < 2^w ∧ A < 2^w ∧ n*M < 2^w ∧
    bits n M < w ∧ t < 2^w ∧ A*t+n < 2^w := by
  intro w t
  have hw : w = A + n.log2 + M.log2 + 10 := by
    simp only [w,width,(frame_spec _).1]
  let u := A + n.log2 + M.log2 + 9
  have hu : w = u+1 := by unfold u; omega
  have hs := size_bound n M
  have hnb : n.log2 + 1 ≤ u := by unfold u; omega
  have hmb : M.log2 + 1 ≤ u := by unfold u; omega
  have htb : A + bits n M ≤ u := by unfold u; omega
  have hn : n < 2 ^ u := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hnb)
  have hm : M < 2 ^ u := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hmb)
  have hu' : 2^u ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hA : A < 2^w := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hv : n*M < 2^w := by
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self Nat.lt_log2_self) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht : t < 2^w := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega : bits n M < w)
  have ha : A*t < 2^u := by
    refine (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self
      (by positivity : 0 < 2 ^ bits n M)).trans_le ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) htb
  refine ⟨by omega,hn.trans_le hu',hm.trans_le hu',hA,hv,by omega,ht,?_⟩
  rw [hu,pow_succ]
  omega

theorem code_spec (A n M : ℕ) :
    let w := width A n M
    let t := 2 ^ bits n M
    (code w A n M).1 = (min t ((A*t+n-1)/n),t) ∧ (code w A n M).2 ≤ opCost w := by
  intro w t
  obtain ⟨hw,hn,hm,hA,hv,hb,ht,hy⟩ := fits A n M
  have hw' : w < 2^w := Nat.lt_two_pow_self
  change 5 < w at hw
  change n < 2^w at hn
  change M < 2^w at hm
  change A < 2^w at hA
  change n*M < 2^w at hv
  change t < 2^w at ht
  change bits n M < w at hb
  change A*t+n < 2^w at hy
  have hj : (n*M).log2 < 2^w := by unfold bits scale at hb; omega
  obtain ⟨ev,cv⟩ := Bit.mul_spec hn hm
  obtain ⟨ej,cj⟩ := logScan_spec hv
  obtain ⟨eb,cb⟩ := Bit.add_spec hj (show 5 < 2^w by omega)
  have eb' : (Bit.add w (n*M).log2 5).1 = bits n M := eb
  obtain ⟨et,ct⟩ := Bit.shl_spec (show 1 < 2^w by omega) (bits n M)
  rw [one_mul] at et
  change (Bit.shl w 1 (bits n M)).1 = t at et
  obtain ⟨ea,ca⟩ := Bit.mul_spec hA ht
  obtain ⟨ey,cy⟩ := Bit.add_spec (show A*t < 2^w by omega) hn
  obtain ⟨ef,cf⟩ := Bit.sub_spec hy (show 1 < 2^w by omega)
  obtain ⟨eq,cq⟩ := Bit.div_spec (show A*t+n-1 < 2^w by omega) hn
  obtain ⟨er,cr⟩ := Bit.min_spec ht
    ((Nat.div_le_self (A*t+n-1) n).trans_lt (show A*t+n-1 < 2^w by omega))
  have hsq := Nat.le_self_pow (show 2 ≠ 0 by decide) (w+1)
  simp only [code,ev,ej,eb',et,ea,ey,ef,eq,er,opCost,true_and]
  omega

theorem g_eq (A n M : ℕ) :
    g A n M = min (2 ^ bits n M) ((A * 2 ^ bits n M + n - 1) / n) :=
  congrArg Prod.fst (code_spec A n M).1

theorem g_le (A n M : ℕ) : g A n M ≤ 2 ^ bits n M := by
  rw [g_eq]
  exact min_le_left _ _

private theorem ceiling (x : ℕ) (hn : 1 ≤ n) :
    (x+n-1)/n = ⌈(x : ℝ) / n⌉₊ := by
  have nh : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have aux (k : ℕ) : (x+n-1)/n ≤ k ↔ ⌈(x : ℝ) / n⌉₊ ≤ k := by
    rw [Nat.ceil_le,div_le_iff₀ nh,← Nat.cast_mul,Nat.cast_le,
      ← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hn,Nat.succ_mul]
    omega
  exact le_antisymm ((aux _).mpr le_rfl) ((aux _).mp le_rfl)

theorem threshold (A M : ℕ) (hn : 1 ≤ n) :
    g A n M = min (2 ^ bits n M) ⌈(A : ℝ) * 2 ^ bits n M / n⌉₊ := by
  rw [g_eq,ceiling _ hn]
  push_cast
  rfl

theorem p_le_one (A n M : ℕ) : p A n M ≤ 1 := by
  apply (div_le_one (by positivity : (0:ℝ) < 2 ^ bits n M)).mpr
  exact_mod_cast g_le A n M

theorem bounds (hn : 1 ≤ n) (hm : 1 ≤ M) :
    0 ≤ p A n M ∧ p A n M ≤ 1 ∧
    (p A n M = 1 ∨ (A:ℝ) ≤ (n:ℝ) * p A n M) ∧
    (n:ℝ) * p A n M ≤ (A:ℝ) + 1 := by
  have nh : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t : ℝ := 2 ^ bits n M
  let y := (A:ℝ) * t / n
  have th : 0 < t := by unfold t; positivity
  have nt : (n:ℝ) ≤ t := by
    have e : n < 2 ^ bits n M :=
      (Nat.le_mul_of_pos_right n hm).trans_lt (Nat.lt_log2_self.trans_le
        (Nat.pow_le_pow_right (by decide) (by unfold bits scale; omega)))
    unfold t
    exact_mod_cast e.le
  have hq : p A n M = min t (⌈y⌉₊ : ℝ) / t := by
    unfold p
    rw [threshold A M hn,Nat.cast_min]
    simp only [t,y,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨by unfold p; positivity,p_le_one A n M,?_,?_⟩
  · rw [hq]
    rcases le_total t (⌈y⌉₊ : ℝ) with h|h
    · left
      rw [min_eq_left h,div_self th.ne']
    · right
      rw [min_eq_right h,← mul_div_assoc,le_div_iff₀ th,mul_comm (n:ℝ)]
      exact (div_le_iff₀ nh).mp (Nat.le_ceil y)
  · rw [hq,← mul_div_assoc,div_le_iff₀ th]
    have hq' := Nat.ceil_lt_add_one (show 0 ≤ y by unfold y; positivity)
    calc
      _ ≤ n * (y+1) := mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans hq'.le) nh.le
      _ = A * t + n := by unfold y; rw [mul_add,mul_div_cancel₀ _ nh.ne',mul_one]
      _ ≤ _ := by rw [add_mul,one_mul]; gcongr

/-- Charge both preliminary length scans, the public width calculation,
and the exact clipped division on binary words. -/
theorem time_le (A n M : ℕ) :
    (ticket A n M).2 ≤ 19 * opCost (A+n+M+10) := by
  have hu : width A n M ≤ A + n + M + 10 := by
    simp only [width,(frame_spec _).1]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_left (Nat.log2_le_self n) _) (Nat.log2_le_self M)) _
  have hb : opCost (width A n M) ≤ opCost (A+n+M+10) := by
    unfold opCost
    gcongr
  have h₁ : (frame n).2 ≤ opCost (A+n+M+10) := by
    apply (frame_spec n).2.trans
    unfold opCost
    gcongr
    · decide
    · have := Nat.log2_le_self n
      omega
  have h₂ : (frame M).2 ≤ opCost (A+n+M+10) := by
    apply (frame_spec M).2.trans
    unfold opCost
    gcongr
    · decide
    · have := Nat.log2_le_self M
      omega
  have hc := (code_spec A n M).2
  simp only [ticket]
  omega

open PolynomialIn in
theorem polynomial (A : ℕ) : PolynomialIn (fun n M => (ticket A n M).2) := by
  have hw := ((((const A).add sites).add accuracy).add (const 10)).add (const 1)
  exact ((const 19).mul ((const 16384).mul (hw.pow 2))).mono (time_le A)

end Paper.NewBasicTicket
