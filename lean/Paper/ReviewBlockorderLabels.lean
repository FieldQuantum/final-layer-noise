import Paper.ReviewBlockorderWindow

/-!
# The three decisions for identical local readouts

A common code for a homogeneous measurement makes the two additional
replacement counts identically zero.  This includes a rounded total
replacement rate of zero.  The resulting local total variation error
is at most sixteen units of the final binary place.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.EffectPrecision (Code)
open Paper.LabelWords (Label choose weight)
open Paper.LabelCounts (counts commonCount localCount clip clip_le clip_mono)
open Paper.Heterogeneous (labelWeight)
open Paper.OracleInput (bits gateBits)
open Paper.CycleCircuit
open Paper.DepthGeometry (Cyclic)

variable {σ : ℕ → Fin 4} {L d b w m r : ℕ} {H : Code} {N : QubitChannel}

noncomputable def threeProb (N : QubitChannel) : Label → ℝ
  | none => 1 - gammaEff N
  | some (true,false) => lamLo N
  | some (true,true) => 1 - lamHi N
  | some (false,_) => 0

theorem three_prob (N : QubitChannel) :
    labelWeight (gammaEff N) (gammaEff N) (fillBias N) = threeProb N := by
  obtain ⟨hl,hle,hh⟩ := lam_bounds N
  have hq : gammaEff N * fillBias N = lamLo N := (rate_bounds hl hle hh).2.2.2.2
  have hg : gammaEff N = 1 - (lamHi N - lamLo N) := rfl
  funext l
  rcases l with _|⟨_|_,_|_⟩ <;> simp [Heterogeneous.labelWeight,bit,threeProb,hq]
  rw [mul_sub,mul_one,hq,hg]
  ring

def threeCount (b : ℕ) (H : Code) : Label → ℕ
  | none => clip (2^b) H.high - clip (2^b) H.low
  | some (true,false) => clip (2^b) H.low
  | some (true,true) => 2^b - clip (2^b) H.high
  | some (false,_) => 0

theorem three_counts {I : Type} [Fintype I] [Nonempty I] (b : ℕ) (H : Code) :
    counts b (fun _ : I => H.high) (fun _ => H.low) = fun _ => threeCount b H := by
  let r := 2^b - clip (2^b) H.high + clip (2^b) H.low
  have he : commonCount b (fun _ : I => H.high) (fun _ => H.low) = r :=
    le_antisymm (inf'_le _ (mem_univ (Classical.arbitrary I)))
      (le_inf' _ _ (fun _ _ => le_rfl))
  have hl := clip_mono (2^b) H.low_le_high
  have hh := clip_le (2^b) H.high
  have hd : r * clip (2^b) H.low / r = clip (2^b) H.low := by
    rcases Nat.eq_zero_or_pos r with hz|hp
    · have hzero : clip (2^b) H.low = 0 := by unfold r at hz; omega
      simp [hzero]
    exact Nat.mul_div_cancel_left _ hp
  funext i l
  unfold counts
  rw [he,show localCount b (fun _ : I => H.high) (fun _ => H.low) i = r by rfl]
  rcases l with _|⟨_|_,_|_⟩ <;> simp only [LabelCounts.split,threeCount,hd,r] <;>
    omega

theorem choose_three (b : ℕ) (H : Code) (a : Fin (2^b)) :
    choose (threeCount b H) a.val =
      if a.val < clip (2^b) H.high - clip (2^b) H.low then none
      else if a.val < clip (2^b) H.high then some (true,false)
      else some (true,true) := by
  have hl := clip_mono (2^b) H.low_le_high
  have hh := clip_le (2^b) H.high
  simp only [LabelWords.choose,threeCount,Nat.sub_add_cancel hl,Nat.add_sub_of_le hh,
    if_pos a.isLt]

theorem three_tv (h : H.Valid N b) :
    tv (threeProb N) (fun l => (threeCount b H l : ℝ) / 2^b) ≤ 16 / (2:ℝ)^b := by
  have hd : 0 < (2^b:ℕ) := by positivity
  have hD : 0 < (2:ℝ)^b := by positivity
  obtain ⟨hl,hle,hh⟩ := lam_bounds N
  have hL := LabelCounts.clip_error hd (z := H.low) ⟨hl,hle.trans hh⟩
    (by simpa using h.spectrum.2)
  have hH := LabelCounts.clip_error hd (z := H.high) ⟨hl.trans hle,hh⟩
    (by simpa using h.spectrum.1)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hL hH
  have hk : |(2:ℝ)^b * (1-gammaEff N) -
      ((clip (2^b) H.high - clip (2^b) H.low : ℕ):ℝ)| ≤ 16 := by
    rw [Nat.cast_sub (clip_mono _ H.low_le_high), gammaEff,rate]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hL
    obtain ⟨h₃,h₄⟩ := abs_le.mp hH
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ht : |(2:ℝ)^b * (1-lamHi N) - ((2^b - clip (2^b) H.high : ℕ):ℝ)| ≤ 8 := by
    rw [Nat.cast_sub (clip_le _ _),Nat.cast_pow,Nat.cast_ofNat,mul_sub,mul_one,
      sub_sub_sub_cancel_left,abs_sub_comm]
    exact hH
  have hu : (∑ l, |(2:ℝ)^b * threeProb N l - threeCount b H l|) ≤ 16 * 2 := by
    simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,threeProb,
      threeCount,mul_zero,Nat.cast_zero,sub_zero,abs_zero,zero_add,add_zero]
    linarith only [hL,hk,ht]
  rw [tv, le_div_iff₀ hD, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    Finset.sum_mul]
  refine (le_of_eq (sum_congr rfl fun l _ => ?_)).trans hu
  rw [← abs_of_pos hD, ← abs_mul, abs_of_pos hD, sub_mul, div_mul_cancel₀ _ hD.ne',
    mul_comm]

theorem three_budget {ε : ℝ} (he : 0 < ε) (hm : 1 ≤ ε*m)
    (h : H.Valid N (bits (L*L) (512*m))) :
    (∑ _i : Site L, tv (threeProb N) (fun l =>
      (threeCount (bits (L*L) (512*m)) H l : ℝ) / 2^bits (L*L) (512*m))) ≤ ε/16 := by
  have hh := OracleInput.coin_budget (L*L) (by positivity : 0 < ε/512)
    (EffectSampler.enlarge hm)
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card (Site L) = L*L by simp [Site]]
  refine (mul_le_mul_of_nonneg_left (three_tv h) (by positivity : (0:ℝ) ≤ ↑(L*L))).trans ?_
  rw [div_eq_mul_inv (8:ℝ)] at hh
  rw [div_eq_mul_inv (16:ℝ)]
  linarith

/-- Pointwise equality on the complete tape, for a single readout code. -/
theorem sample_three [Nonempty (Site L)] {U : Gates σ L d} {z : CyclePrecision.Input σ L d}
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (h : H.Valid N b) (hz : CyclePrecision.Answers U (r+10) z) (hw : w ≤ L)
    (s : ReadoutSeeds.Seed L b) :
    (EffectTableSampler.sample r w (fun _ => H) z s).1 =
      LabelWords.simulate
        (CyclePrecision.build (CycleEffectTable.prepare r (edges_touching_nonempty hσ hL hd)
          (fun _ => H.rotation (r+10)) z)) w (fun _ => threeCount b H) s := by
  rw [EffectTableSampler.sample_expanded (M := fun _ => N) hσ hL hd (fun _ => h) hz hw,
    three_counts]

end Paper.ReviewBlockorder
