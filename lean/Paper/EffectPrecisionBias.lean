import Paper.ReviewDeletionPrecision
import Paper.LabelCountsMachine

/-!
# Precision of the individual conditional probabilities in S7

The label sampler needs only the joint masses. This separate calculation
also certifies the manuscript's statement about the conditional probabilities
themselves. Four dyadic replies suffice, with precision overhead logarithmic
in the number of sites and a constant depending on the rate coefficient.
-/

set_option autoImplicit false

namespace Paper.EffectPrecision
open FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.LabelCounts Paper.TensorCost

/-- Use the two common entries of the integer split at an auxiliary scale.
The returned pair has denominator `2^(p+5)`. -/
def biasMachine (A b p : ℕ) (z : RawEffect) : (Bool → ℕ) × ℕ :=
  let h := RawEffect.read A b z
  let s := EffectMachine.machine b 0 h.1
  let u := prepare b s.1.1 s.1.2.1
  let a := Bit.shl 1 1 (p+5)
  let v := row (width b) u.1.1 u.1.2.1 u.1.2.2 a.1
  (fun x => v.1 (some (true,x)), h.2+s.2+u.2+a.2+v.2+32*(b+1))

private theorem normalized_bias {q : ℝ} {g r l p : ℕ}
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hg : g = 2^(p+5)) (hgr : g ≤ r)
    {t : ℝ} (hr : |t - r| ≤ 16) (hl : |t*q - l| ≤ 8) :
    |q - (↑(g*l/r : ℕ) : ℝ) / 2^(p+5)| ≤ 1/2^p := by
  have he : |(r:ℝ)*q-l| ≤ 24 := by
    apply (abs_sub_le _ (t*q) _).trans
    rw [← sub_mul, abs_mul, abs_of_nonneg hq.1,abs_sub_comm (r:ℝ) t]
    exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hq.2).trans hr) hl).trans_eq
      (by norm_num)
  have h := common_zero_error hgr he
  have hg' : (g:ℝ) = 2^(p+5) := by exact_mod_cast hg
  rw [hg'] at h
  have hp : (0:ℝ) < 2^(p+5) := by positivity
  rw [sub_div' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm q]
  apply h.trans
  rw [pow_add,← mul_assoc,div_mul_cancel₀ _ (by positivity : (2:ℝ)^p ≠ 0)]
  norm_num

private theorem biasMachine_spec {A b p : ℕ} {M : QubitChannel} {z : RawEffect}
    (hp : p ≤ b) (hz : z.Encodes A) (ha : z.Answers (b+1) M)
    (hγ : (2:ℝ)^(p+5)*2 ≤ 2^b * gammaEff M) :
    let v := biasMachine A b p z
    v.1 false + v.1 true = 2^(p+5) ∧
    (∀ x, |bit (fillBias M) x - (v.1 x:ℝ)/2^(p+5)| ≤ 1/2^p) ∧
    v.2 ≤ 2097152 * (A+b+20)^2 := by
  let H := (RawEffect.read A b z).1
  have hv : H.Valid M b := RawEffect.read_valid hz ha
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hv.width
  obtain ⟨hs,cs⟩ := EffectMachine.machine_spec 0 h₀ h₁ h₂ h₃
  let hi := fun _ : Unit => H.high
  let lo := fun _ : Unit => H.low
  let N := fun _ : Unit => M
  let r := localCount b hi lo ()
  let l := clip (2^b) H.low
  let g : ℕ := 2^(p+5)
  have hh : Ready b hi lo := ready_of_spectrum N (fun _ => H.low_le_high)
    (fun _ => hv.spectrum.1) (fun _ => hv.spectrum.2)
  obtain ⟨hr,hl,_⟩ := count_bounds b hi lo hh.ordered ()
  obtain ⟨her,hel⟩ := spectrum_errors N b hi lo (fun _ => hv.spectrum.1)
    (fun _ => hv.spectrum.2) ()
  change |((2^b:ℕ):ℝ)*gammaEff M - r| ≤ 16 at her
  change |((2^b:ℕ):ℝ)*gammaEff M*fillBias M - l| ≤ 8 at hel
  have hg : g ≤ r := by
    have h₄ : (16:ℝ) ≤ 2^(p+5) := by
      rw [pow_add]
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := p)]
    push_cast at her
    exact_mod_cast (show (2:ℝ)^(p+5) ≤ r by linarith [(abs_le.mp her).2])
  obtain ⟨hL,hLH,hH⟩ := lam_bounds M
  have hq : fillBias M ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(rate_bounds hL hLH hH).2.2.1, (rate_bounds hL hLH hH).2.2.2.1⟩
  have hacc := normalized_bias (p := p) hq rfl hg her hel
  obtain ⟨hc,_,_⟩ := split_valid (l := l) hl hg
  obtain ⟨hu,cu⟩ := prepare_spec (hh.upper ()) (hh.lower ())
  obtain ⟨hd,cd⟩ := Bit.shl_spec (by decide : 1 < (2:ℕ)^1) (p+5)
  rw [one_mul] at hd
  obtain ⟨hw,cw⟩ := row_spec (width_big b) hr hl hg
  have cr := (RawEffect.read_spec hz b).2
  dsimp only [biasMachine]
  rw [hs]
  dsimp only
  rw [hu,hd]
  dsimp only
  unfold localCount g at hw cw
  rw [hw]
  constructor
  · exact Nat.add_sub_of_le hc
  constructor
  · intro x
    cases x
    · exact hacc
    · change |(1 - fillBias M) - ((g-g*l/r : ℕ):ℝ)/2^(p+5)| ≤ 1/2^p
      rw [Nat.cast_sub hc, sub_div,show (g:ℝ) = 2^(p+5) by simp [g],
        div_self (by positivity : (2:ℝ)^(p+5) ≠ 0),sub_sub_sub_cancel_left, abs_sub_comm]
      exact hacc
  · unfold RawEffect.budget OracleInput.adaptCost OracleInput.adaptWidth at cr
    unfold LabelCounts.width at cu cw ⊢
    dsimp only [hi,lo,H] at cs cu cw ⊢
    nlinarith only [cr,cs,cu,cd,cw,hp]

/-- A fixed depth-dependent constant can be chosen before the size, site,
basis, accuracy and dyadic replies. All four replies are requested at
`p + log₂ n + c + 8` digits. The cost after those replies is quadratic
in their width plus the working precision. -/
theorem bias_precision {K : ℝ} (hK : 0 < K) :
    ∃ c : ℕ, ∀ {n : ℕ} {g ε : ℝ} {M : QubitChannel},
      2 ≤ n → 0 < ε → ε ≤ 1 → K * Real.log (2/ε) ≤ n*g → g ≤ gammaEff M →
      ∀ {A p : ℕ} {z : RawEffect},
      let b := p + n.log2 + c + 7
      z.Encodes A → z.Answers (b+1) M →
      let v := biasMachine A b p z
      v.1 false + v.1 true = 2^(p+5) ∧
      (∀ x, |bit (fillBias M) x - (v.1 x:ℝ)/2^(p+5)| ≤ 1/2^p) ∧
      v.2 ≤ 2097152 * (A+b+20)^2 := by
  let c := ⌈1 / (K * Real.log 2)⌉₊
  have hk : 0 < K * Real.log 2 := mul_pos hK (Real.log_pos (by norm_num))
  have hc : 1 ≤ (2:ℝ)^c * (K * Real.log 2) := by
    apply (div_le_iff₀ hk).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := c)).le)
  refine ⟨c,?_⟩
  intro n g ε M hn he he' h hg A p z b hz ha
  have hn' : 0 < n := by omega
  have hb := (common_positive hK hn' he he' h).2.trans hg
  have hl := (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp hb
  have hu : (n:ℝ) ≤ 2^(n.log2 + 1) := by exact_mod_cast (Nat.lt_log2_self (n := n)).le
  have hγ := (div_pos hk (by positivity : (0:ℝ) < n)).le.trans hb
  have hf := hc.trans (mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left hu hγ)) (by positivity))
  apply biasMachine_spec (by unfold b; omega) hz ha
  calc
    _ = (2:ℝ)^(p+5)*2*1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by
      rw [show b = (p+5)+1+c+(n.log2+1) by unfold b; omega,
        pow_add _ ((p+5)+1+c) (n.log2+1), pow_add _ _ c, pow_add _ (p+5) 1, pow_one]
      ring

end Paper.EffectPrecision
