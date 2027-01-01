import Paper.Seeded.ColumnTheorem

/-!
# Independent inspection of the fixed scan and register reservations

These statements expose the size requirements hidden by a final
existential polynomial. The bounds hold before averaging, even if
some masked queries have zero mass.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnProfile
open Paper.Seeded.Circuit Paper.Seeded.FinitePrecision Paper.Seeded.ColumnPrecision Paper.Seeded.ColumnOracle
open Paper.Seeded.ColumnBudget Paper.Seeded.ColumnInput Paper.Seeded.ColumnSchedule Paper.Seeded.ColumnLocal
open Paper.Seeded.ColumnSweep Paper.Seeded.ColumnSample Paper.Seeded.ColumnReadout

variable {L d b : ℕ} {γ : ℝ} {E : Encoder} {y : ℤ}

theorem profile (hE : Accurate (precision L d b) E)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hy : |(y:ℝ)/2^(b+1) - γ| ≤ 1/2^(b+1))
    (U : Gates L d) (w : ℕ) :
    let p := precision L d b
    let k := registers L d w b
    let G := ColumnProgram.loadLayers p (coded E U)
    let H := slots d w
    8*H ≤ k ∧ (16^H)^2 ≤ (2:ℕ)^k ∧ 2^b ≤ (2:ℕ)^k ∧
    y.natAbs < 2^(b+2) ∧
    (∀ j a c, max (E (U j) a c).1.natAbs (E (U j) a c).2.natAbs < 2^(p+3)) ∧
    32*G.flatten.length*(16*(p+2)+5) + (16*(b+1)+5) ≤ prepare L d b ∧
    (∀ T i, setupScan G d w T i ≤ setupOps L d H) ∧
    (∀ a : Seeds L b, (simulate G d w (ColumnOracle.round y) a).peak ≤ 2^k) ∧
    ColumnArithmetic.Correct k := by
  intro p k
  rw [show ColumnProgram.loadLayers p (coded E U) = coded (convert E) U from ColumnProgram.load_eq hE U]
  intro G H
  have hv : Valid G d w (p+2) := valid (close hE) U w
  have hk : 8*H ≤ k := by unfold k registers H; dsimp only; omega
  have ha : (16^H)^2 ≤ (2:ℕ)^k := by
    rw [← show (2:ℕ)^4 = 16 by decide, ← pow_mul, ← pow_mul, show 4*(H*2) = 8*H by ring]
    exact Nat.pow_le_pow_right (by decide) hk
  refine ⟨hk,ha,Nat.pow_le_pow_right (by decide) (ColumnBitDraw.room L d w b).seed,
    noise_bits hg hg' hy, fun j a c => gate_bits hE (U j) a c, ?_,
    setup_covers hv, ?_, ColumnArithmetic.correct _⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hv.2.1)) _
  · intro a
    have hr := resource hv (ColumnOracle.round y)
      (ColumnNoise.clip_input_size hg hg' (round_error hy)) a
    exact hr.2.trans (Nat.pow_le_pow_right (by decide)
      (show scale L (p+2) H + 1 + b ≤ k by unfold k registers p H; dsimp only; omega))

end Paper.Seeded.ColumnProfile
