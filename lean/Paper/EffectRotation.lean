import Paper.EffectData

/-!
# Entrywise accuracy of the computed change of basis

For SM S7 every rotation is computed before the circuit is used. The same
effect table determines the mathematical basis and its integer approximation.
-/
set_option autoImplicit false
namespace Paper.EffectPrecision
open Finset Matrix Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.RotationTable
namespace Code
noncomputable section

theorem swap_close {r : ℕ} {W : Gate Qubit} {z : SingleCode} (h : SingleClose r W z) :
    SingleClose r (W * pauliXGate) (swapCode z) := by
  intro i j
  have hx : (W * pauliXGate).val i j = W.val i (1-j) := by
    change (W.val * pauliXGate.val) i j = _
    fin_cases j <;> simp [pauliXGate, pauli, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hx]
  exact h i (1-j)

theorem directed_close (r : ℕ) {t x y : ℤ} (ht : 0 ≤ t) (hg : 0 < PivotApprox.gap t x y) :
    SingleClose r (directed t x y ht hg) (forward r t x y) := by
  obtain ⟨ha,hb,hc⟩ := PivotApprox.approx_spec r ht hg
  simp only [one_div] at ha hb hc
  apply singleClose_of_components
  all_goals
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [directed,turn,frame,forward,off,Complex.div_ofReal_re,Complex.div_ofReal_im]
  all_goals first | assumption | positivity | (rw [neg_div,neg_neg]; assumption) | (rw [neg_div,neg_sub_neg,abs_sub_comm]; assumption)

/-- Accuracy at any requested precision, independent of the spectral gap.
The integer branch does not inspect the exact effect. -/
theorem rotation_close (H : Code) (r : ℕ) : SingleClose r H.basis (H.rotation r) := by
  unfold rotation basis
  by_cases hs : H.rad ≤ 64
  · rw [if_pos hs, if_pos hs]
    intro i j
    rw [identity_exact, sub_self, norm_zero]
    positivity
  have hg : 0 < H.gap := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < H.rad by omega))
  rw [if_neg hs, if_neg hs, basisExact, dif_pos hg]
  by_cases h : H.b ≤ H.a
  · rw [if_pos h, dif_pos h]
    exact directed_close r _ _
  · rw [if_neg h, dif_neg h]
    exact swap_close (directed_close r _ _)

theorem rounded_gap (H : Code) :
    (Nat.sqrt H.rad : ℝ) ≤ H.gap ∧ H.gap ≤ (Nat.sqrt H.rad : ℝ) + 1 := by
  refine ⟨Real.le_sqrt_of_sq_le ?_, (Real.sqrt_le_left (by positivity)).mpr ?_⟩
  · exact_mod_cast Nat.sqrt_le' H.rad
  · exact_mod_cast (Nat.lt_succ_sqrt' H.rad).le

theorem half_integer (q : ℤ) : |((q/2:ℤ):ℝ) - q/2| ≤ 1/2 := by
  have h1 : (2:ℝ) * ↑(q/2:ℤ) ≤ q := by exact_mod_cast (by omega : 2*(q/2) ≤ q)
  have h2 : (q:ℝ) ≤ (2:ℝ) * ↑(q/2:ℤ) + 1 :=
    by exact_mod_cast (by omega : q ≤ 2*(q/2)+1)
  rw [abs_le]
  constructor <;> linarith

theorem rounded_spec (H : Code) : |(H.high:ℝ) - H.plus| ≤ 1 ∧ |(H.low:ℝ) - H.minus| ≤ 1 := by
  have h1 := abs_le.mp (half_integer (H.a + H.b + (Nat.sqrt H.rad : ℤ)))
  have h2 := abs_le.mp (half_integer (H.a + H.b - (Nat.sqrt H.rad : ℤ)))
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at h1 h2
  rw [high, low, plus, minus, abs_le, abs_le]
  obtain ⟨ha,hb⟩ := H.rounded_gap
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Four real components queried with one unit of error in the last place. -/
structure Valid (H : Code) (M : QubitChannel) (k : ℕ) : Prop where
  tl : |(effect0 M 0 0).re - H.a / (2:ℝ)^k| ≤ 1 / 2^k
  br : |(effect0 M 1 1).re - H.b / (2:ℝ)^k| ≤ 1 / 2^k
  re : |(effect0 M 0 1).re - H.x / (2:ℝ)^k| ≤ 1 / 2^k
  im : |(effect0 M 0 1).im - H.y / (2:ℝ)^k| ≤ 1 / 2^k

end
end Code
end Paper.EffectPrecision
