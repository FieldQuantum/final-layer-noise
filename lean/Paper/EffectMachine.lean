import Paper.EffectMachineSpectrum
import Paper.EffectValid

/-!
# Bit implementation of the sitewise measurement preprocessing

The input is the four signed words for the measured effect, with b
fractional bits. The returned table has the two signed label numerators at
that precision and the four complex rotation entries at the gate precision.
The tests use the computed radicand and the sign of a computed difference.
The pivot subroutine is called at most once per site.
-/

set_option autoImplicit false
namespace Paper.EffectMachine
open Paper.EffectPrecision Paper.TensorCost
open Paper.RotationTable (SingleCode identityCode SingleClose)
open Paper.PivotApprox (widen)

variable {b : ℕ} {H : Code}

/-- Reading the sign of a signed difference also handles equality. -/
def nonnegative : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

theorem nonnegative_iff (t : ℤ) : nonnegative t = true ↔ 0 ≤ t := by
  cases t <;> simp [nonnegative]

/-- Assemble a two-by-two table by sign changes and copies of the three
pivot outputs. -/
def entries (z : ℤ × ℤ × ℤ) : SingleCode :=
  fun i j => if i = j then (z.1, 0) else
    if i = 0 then (z.2.1, z.2.2) else (-z.2.1, z.2.2)

/-- Charge for computing the signed difference, selecting the pivot,
copying the words and conditionally exchanging the two columns. -/
def pivotBits (b r : ℕ) (H : Code) : SingleCode × ℕ :=
  let t := Bit.isub (b+2) H.a H.b
  if nonnegative t.1 then
    let z := PivotApprox.machine (b+3) r t.1 H.x H.y
    (entries z.1, t.2 + z.2 + 256*(b+r+20))
  else
    let z := PivotApprox.machine (b+3) r (-t.1) H.x (-H.y)
    (Code.swapCode (entries z.1), t.2 + z.2 + 256*(b+r+20))

theorem pivotBits_spec (r : ℕ) (ha : H.a.natAbs < 2^(b+2)) (hb : H.b.natAbs < 2^(b+2))
    (hx : H.x.natAbs < 2^(b+2)) (hy : H.y.natAbs < 2^(b+2)) :
    (pivotBits b r H).1 =
      (if H.b ≤ H.a then Code.forward r (H.a-H.b) H.x H.y
       else Code.swapCode (Code.forward r (H.b-H.a) H.x (-H.y))) ∧
    (pivotBits b r H).2 ≤ 524288*(b+r+20)^2 := by
  obtain ⟨ht,kt⟩ := Bit.isub_spec ha hb
  have hx' := widen hx (show b+2 ≤ b+3 by omega)
  have hy' := widen hy (show b+2 ≤ b+3 by omega)
  by_cases h : H.b ≤ H.a
  · obtain ⟨hz,kz⟩ := PivotApprox.machine_spec r (diff_size ha hb) hx' hy'
    simp only [pivotBits,ht,nonnegative_iff,sub_nonneg,if_pos h,hz]
    exact ⟨rfl, by nlinarith only [kt,kz]⟩
  · obtain ⟨hz,kz⟩ := PivotApprox.machine_spec r (diff_size hb ha) hx'
      (show (-H.y).natAbs < 2^(b+3) by rwa [Int.natAbs_neg])
    simp only [pivotBits,ht,nonnegative_iff,sub_nonneg,if_neg h,neg_sub,hz]
    exact ⟨rfl, by nlinarith only [kt,kz]⟩

/-- The small-gap branch constructs its own scale by shifting one. -/
def rotationBits (b r : ℕ) (H : Code) (g : ℕ) : SingleCode × ℕ :=
  let test := Bit.le (2*(b+3)+2) g 64
  if test.1 then
    let d := Bit.shl 1 1 (r+1)
    (fun i j => if i = j then (d.1,0) else (0,0), test.2 + d.2 + 128*(b+r+20))
  else
    let z := pivotBits b r H
    (z.1, test.2 + z.2 + 128*(b+r+20))

theorem rotationBits_spec (r : ℕ) (ha : H.a.natAbs < 2^(b+2)) (hb : H.b.natAbs < 2^(b+2))
    (hx : H.x.natAbs < 2^(b+2)) (hy : H.y.natAbs < 2^(b+2))
    (hg : H.rad < 2^(2*(b+3)+2)) :
    (rotationBits b r H H.rad).1 = H.rotation r ∧
    (rotationBits b r H H.rad).2 ≤ 600000*(b+r+20)^2 := by
  have hc : 64 < (2:ℕ)^(2*(b+3)+2) :=
    (by decide : 64 < (2:ℕ)^7).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨ht,kt⟩ := Bit.le_spec hg hc
  by_cases h : H.rad ≤ 64
  · obtain ⟨hd,kd⟩ := Bit.shl_spec (by decide : 1 < (2:ℕ)^1) (r+1)
    rw [one_mul] at hd
    simp only [rotationBits,ht,decide_eq_true_eq,Code.rotation,if_pos h,hd,
      Nat.cast_pow,Nat.cast_ofNat,identityCode]
    exact ⟨rfl, by nlinarith only [kt,kd]⟩
  · obtain ⟨hz,kz⟩ := pivotBits_spec r ha hb hx hy
    simp only [rotationBits,ht,decide_eq_true_eq,Code.rotation,if_neg h,hz]
    exact ⟨trivial, by nlinarith only [kt,kz]⟩

/-- One radicand, one square root for the eigenvalues and one rotation
with the same gap test. The numerical values are computed from integers
alone, independently of the channel witnessing the error bounds. -/
def machine (b r : ℕ) (H : Code) : (ℤ × ℤ × SingleCode) × ℕ :=
  let g := radBits b H
  let p := spectrumBits b H g.1
  let z := rotationBits b r H g.1
  ((p.1.1,p.1.2,z.1),g.2 + p.2 + z.2 + 128*(b+r+20))

theorem machine_spec (r : ℕ) (ha : H.a.natAbs < 2^(b+2)) (hb : H.b.natAbs < 2^(b+2))
    (hx : H.x.natAbs < 2^(b+2)) (hy : H.y.natAbs < 2^(b+2)) :
    (machine b r H).1 = (H.high,H.low,H.rotation r) ∧
    (machine b r H).2 ≤ 1048576*(b+r+20)^2 := by
  obtain ⟨hg,hs,kg⟩ := radBits_spec ha hb hx hy
  obtain ⟨hp,kp⟩ := spectrumBits_spec ha hb hs
  obtain ⟨hz,kz⟩ := rotationBits_spec r ha hb hx hy hs
  simp only [machine,hg,hp,hz]
  exact ⟨trivial, by nlinarith only [kg,kp,kz]⟩

open Paper.Circuit Paper.ChannelsConcrete

/-- The counted results have the spectral accuracy required for the
five-label decoder and the rotation accuracy required by the gate table. -/
theorem machine_valid (r : ℕ) {M : QubitChannel} (h : H.Valid M b)
    (ha : H.a.natAbs < 2^(b+2)) (hb : H.b.natAbs < 2^(b+2))
    (hx : H.x.natAbs < 2^(b+2)) (hy : H.y.natAbs < 2^(b+2)) :
    let z := (machine b r H).1
    z.2.1 ≤ z.1 ∧
    |(z.1:ℝ) / 2^b - lamHi M| ≤ 8 / 2^b ∧
    |(z.2.1:ℝ) / 2^b - lamLo M| ≤ 8 / 2^b ∧
    SingleClose r H.basis z.2.2 ∧
    (machine b r H).2 ≤ 1048576*(b+r+20)^2 := by
  obtain ⟨he,hc⟩ := machine_spec r ha hb hx hy
  rw [he]
  exact ⟨H.low_le_high,h.spectrum.1,h.spectrum.2,H.rotation_close r,hc⟩

/-- One call per site, with all three outputs shared by the two later stages. -/
theorem batch_spec {I : Type} [Fintype I] (r : ℕ) (T : I → Code)
    (hw : ∀ i, (T i).a.natAbs < 2^(b+2) ∧ (T i).b.natAbs < 2^(b+2) ∧
      (T i).x.natAbs < 2^(b+2) ∧ (T i).y.natAbs < 2^(b+2)) :
    (fun i => (machine b r (T i)).1) =
      (fun i => ((T i).high,(T i).low,(T i).rotation r)) ∧
    (∑ i, (machine b r (T i)).2) ≤ Fintype.card I * (1048576*(b+r+20)^2) := by
  have hs (i : I) := machine_spec r (hw i).1 (hw i).2.1 (hw i).2.2.1 (hw i).2.2.2
  refine ⟨funext fun i => (hs i).1, ?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hs i).2)

end Paper.EffectMachine
