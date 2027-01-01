import Paper.ReviewDeletionNorm
import Paper.EffectMachine
import Paper.EffectRaw
import Paper.EffectSampler

/-!
# Dyadic threshold and local arithmetic in S7

The dyadic threshold in the exposition can be chosen in the
half-open interval specified there. The sampler uses a finer scale
to budget basis approximation and labels with one set of words.
-/
set_option autoImplicit false
namespace Paper.EffectPrecision
open Finset Matrix Real FinalLayer Paper.Circuit Paper.ChannelsConcrete
open scoped Matrix.L2OpNorm
noncomputable section

theorem dyadic_threshold {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ t : ℕ, ε / (32*n) < 1 / (2:ℝ)^t ∧ 1 / (2:ℝ)^t ≤ ε / (16*n) := by
  let x := (16*(n:ℝ))/ε
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 1 ≤ x := (le_div_iff₀ he).mpr (by linarith)
  have hx' : 0 < x := by linarith
  have hp : 0 < log 2 := Real.log_pos (by norm_num)
  let t := ⌈log x/log 2⌉₊
  have hu : x ≤ 2^t := by
    have h := (div_le_iff₀ hp).mp (show log x/log 2 ≤ (t:ℝ) from Nat.le_ceil _)
    have hh := (log_le_iff_le_exp hx').mp h
    rwa [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at hh
  have hl : (2:ℝ)^t < x*2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg (log_nonneg hx) hp.le)
    have hh : (t:ℝ)*log 2 < log x+log 2 := by
      have h' := mul_lt_mul_of_pos_right h hp
      rw [add_mul,div_mul_cancel₀ _ hp.ne', one_mul] at h'
      exact h'
    simpa only [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2), exp_add,exp_log hx'] using
      Real.exp_lt_exp.mpr hh
  unfold x at hl hu
  rw [div_mul_eq_mul_div,lt_div_iff₀ he] at hl
  rw [div_le_iff₀ he] at hu
  refine ⟨t,?_,?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

theorem Code.physical_gap (H : Code) (k : ℕ) :
    (H.plus / 2^k - H.minus / 2^k)^2 =
      ((H.matrix k 0 0).re - (H.matrix k 1 1).re)^2 + 4 * ‖H.matrix k 0 1‖^2 := by
  rw [← sub_div,show H.plus - H.minus = H.gap by unfold Code.plus Code.minus; ring,
    div_pow,H.gap_sq,H.rad_real,H.matrix_entries]
  change _ = ((H.a:ℝ)/2^k - (H.b:ℝ)/2^k)^2 +
    4 * ‖(⟨H.x / (2:ℝ)^k,H.y / (2:ℝ)^k⟩ : ℂ)‖^2
  rw [Complex.sq_norm, Complex.normSq_apply]
  dsimp only
  ring

theorem code_threshold (M : QubitChannel) (t : ℕ) :
    let ν := 1 / (2:ℝ)^t
    let k := t+4
    ∃ H : Code, H.Valid M k ∧ (H.matrix k).IsHermitian ∧
      ‖H.matrix k - effect0 M‖ ≤ ν/4 ∧
      |H.plus/2^k - lamHi M| ≤ ν/4 ∧ |H.minus/2^k - lamLo M| ≤ ν/4 ∧
      (H.rad ≤ 64 ↔ H.plus/2^k - H.minus/2^k ≤ ν/2) ∧
      ‖spectral H.basis (lamHi M) (lamLo M) - effect0 M‖ ≤ ν := by
  intro ν k
  obtain ⟨z,hz,_⟩ := RawEffect.exists_answers (k+1) M
  let H := RawEffect.data k z
  have hv : H.Valid M k := hz.valid
  have he : (16:ℝ)/2^k = ν := by unfold k ν; rw [pow_add]; ring
  have he' : (4:ℝ)/2^k = ν/4 := by rw [← he]; ring
  have hh : (H.matrix k).IsHermitian := by rw [H.matrix_spec]; exact spectral_hermitian _ _ _
  obtain ⟨ha,hb,_⟩ := compare M hv.close (div_le_div_of_nonneg_right H.sorted (by positivity))
  refine ⟨H,hv,hh,?_,?_,?_,?_,?_⟩
  · rw [norm_sub_rev, H.matrix_spec,←he']
    exact hv.close.norm (effect0_isHermitian M) (spectral_hermitian _ _ _)
  · rwa [abs_sub_comm,←he']
  · rwa [abs_sub_comm,←he']
  · rw [← he]
    exact H.small_iff _
  · rw [norm_sub_rev,←he]
    exact hv.basis.norm (effect0_isHermitian M) (spectral_hermitian _ _ _)

theorem rotation_precision {M : QubitChannel} {t : ℕ} {H : Code}
    (h : H.Valid M (t+4)) (p : ℕ) :
    let ν := 1/(2:ℝ)^t
    let z := EffectMachine.machine (t+4) p H
    RotationTable.SingleClose p H.basis z.1.2.2 ∧
    z.2 ≤ 1048576*(t+p+24)^2 ∧
    (PivotApprox.width (t+4+3) p : ℝ) = p + Real.log (1/ν)/Real.log 2 + 23 := by
  intro ν z
  obtain ⟨ha,hb,hx,hy⟩ := h.width
  obtain ⟨_,_,_,hc,ht⟩ := EffectMachine.machine_valid p h ha hb hx hy
  refine ⟨hc,by simpa [z, Nat.add_assoc, Nat.add_comm,Nat.add_left_comm] using ht,?_⟩
  unfold ν PivotApprox.width
  rw [one_div_one_div,Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  push_cast
  ring

theorem common_positive {K g ε : ℝ} {n : ℕ}
    (hK : 0 < K) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (h : K * log (2/ε) ≤ n*g) :
    0 < K * log 2 / n ∧ K * log 2 / n ≤ g := by
  refine ⟨div_pos (mul_pos hK (Real.log_pos (by norm_num))) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm g]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num)
    ((le_div_iff₀ he).mpr (by linarith))) hK.le).trans h

theorem split_budgets {n m : ℕ} {ε : ℝ} (he : 0 < ε) (hm : 1 ≤ ε*m) :
    let b := OracleInput.bits n (512*m)
    let ν := 16/(2:ℝ)^b
    (n:ℝ)*ν ≤ ε/16 ∧
    (n:ℝ)*(122/2^b) ≤ ε/16 ∧
    (n:ℝ)*(2/2^b) ≤ ε/4+ε/8 ∧
    (n:ℝ)*ν + ε/2 + ε/4 + ε/8 + ε/16 ≤ ε := by
  intro b ν
  have hh : (n:ℝ)*(8/2^b) ≤ (ε/512)/2 := OracleInput.coin_budget n (by positivity)
    (EffectSampler.enlarge hm)
  unfold ν
  simp only [div_eq_mul_inv] at hh ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end
end Paper.EffectPrecision
