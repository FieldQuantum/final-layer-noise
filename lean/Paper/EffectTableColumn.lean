import Paper.EffectTableProjector
import Paper.EffectValid

/-!
# Stable normalization of the upper projector column

The integer pivot of EffectData and the normalized projector column
of SM S7 give the same first eigenvector. The complementary vector can
differ by the global sign arising from exchanging the two coordinates.
-/

set_option autoImplicit false
namespace Paper.EffectPrecision.Code
open Finset Matrix Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete
noncomputable section

/-- Ties select the zeroth column. -/
def columnIndex (H : Code) : Qubit := if H.b ≤ H.a then 0 else 1

theorem larger_diagonal (H : Code) (k : ℕ) (i : Qubit) :
    (H.matrix k i i).re ≤ (H.matrix k H.columnIndex H.columnIndex).re := by
  have ha : (H.matrix k 0 0).re = (H.a:ℝ)/2^k := by rw [matrix_entries]; rfl
  have hb : (H.matrix k 1 1).re = (H.b:ℝ)/2^k := by rw [matrix_entries]; rfl
  by_cases h : H.b ≤ H.a
  · have ht : (H.b:ℝ)/2^k ≤ (H.a:ℝ)/2^k :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    fin_cases i <;> simp [columnIndex,h,ha,hb,ht]
  · have ht : (H.a:ℝ)/2^k ≤ (H.b:ℝ)/2^k :=
      div_le_div_of_nonneg_right (by exact_mod_cast (le_of_not_ge h)) (by positivity)
    fin_cases i <;> simp [columnIndex,h,ha,hb,ht]

private theorem directed_entry {t x y : ℤ} (ht : 0 ≤ t)
    (hg : 0 < PivotApprox.gap t x y) :
    ∃ p : ℝ, 0 < p ∧ 1/2 ≤ p^2 ∧ (directed t x y ht hg).val 0 0 = p := by
  have ht' : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  have hm := zero_lt_one.trans_le (PivotApprox.length_one ht hg)
  have hs : (PivotApprox.gap t x y)^2 = ((t:ℝ)-0)^2 + 4*‖off x y‖^2 := by
    rw [sub_zero,off_sq,PivotApprox.gap,Real.sq_sqrt (by positivity)]
  have hp := pivot_lower (length_sq t x y)
    (show PivotApprox.top t x y = PivotApprox.gap t x y + (t:ℝ) - 0 by rw [sub_zero]; rfl)
    hs ht' hg hm
  refine ⟨_,div_pos (add_pos_of_pos_of_nonneg hg ht') hm,hp,?_⟩
  simp [directed,turn,frame,PivotApprox.top]

/-- The selected coordinate of the top eigenvector is positive real.
The lower bound does not depend on the orientation of the eigenbasis. -/
theorem chosen_entry (H : Code) (hg : 64 < H.rad) :
    ∃ p : ℝ, 0 < p ∧ 1/2 ≤ p^2 ∧ H.basis.val 0 H.columnIndex = p := by
  have hp : 0 < H.gap := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < H.rad by omega))
  rw [basis,if_neg (not_le.mpr hg),basisExact,dif_pos hp,columnIndex]
  by_cases h : H.b ≤ H.a
  · rw [dif_pos h,if_pos h]
    exact directed_entry _ _
  · rw [dif_neg h,if_neg h]
    have he (V : Gate Qubit) : (V * pauliXGate).val 0 1 = V.val 0 0 := by
      change (V.val * pauliXGate.val) 0 1 = _
      simp [pauliXGate,pauli,Matrix.mul_apply,Fin.sum_univ_two]
    simp only [he]
    exact directed_entry _ _

/-- The positive column norm justifies the division, and the resulting
vector is exactly the conjugate of row zero of the computed rotation. -/
theorem normalized_column (H : Code) (hg : 64 < H.rad) :
    let j := H.columnIndex
    let P := upperProjector H.basis
    let v := fun i => P i j
    mass v = (P j j).re ∧ 1/2 ≤ mass v ∧
      ∀ i, v i / (Real.sqrt (mass v) : ℂ) = star (H.basis.val 0 i) := by
  intro j P v
  obtain ⟨p,hp,hh,he⟩ := H.chosen_entry hg
  change H.basis.val 0 j = (p:ℂ) at he
  have hm : mass v = (P j j).re := upperProjector_mass H.basis j
  have hs : mass v = p^2 := by
    rw [hm]
    unfold P
    rw [upperProjector_apply,he]
    simp [sq]
  refine ⟨hm,hh.trans_eq hs.symm,?_⟩
  intro i
  rw [hs,Real.sqrt_sq hp.le]
  unfold v P
  rw [upperProjector_apply,he,mul_div_cancel_right₀ _ (by exact_mod_cast hp.ne')]

/-- The second eigenvector is the standard orthogonal complement up
to the sign from exchanging the two coordinates. -/
theorem complementary_column (H : Code) (hg : 64 < H.rad) :
    let s : ℂ := if H.b ≤ H.a then 1 else -1
    let v := fun i => star (H.basis.val 0 i)
    star (H.basis.val 1 0) = -s * star (v 1) ∧
    star (H.basis.val 1 1) = s * star (v 0) := by
  have hp : 0 < H.gap := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < H.rad by omega))
  rw [basis,if_neg (not_le.mpr hg),basisExact,dif_pos hp]
  by_cases h : H.b ≤ H.a
  · simp [h,directed,turn,frame]
  · simp [h,directed,turn,frame,pauliXGate,pauli,Matrix.mul_apply,Fin.sum_univ_two]

theorem projector_eigen (H : Code) (k : ℕ) (hg : 64 < H.rad) :
    H.matrix k * upperProjector H.basis =
      ((H.plus / 2^k:ℝ):ℂ) • upperProjector H.basis := by
  rw [basis,if_neg (not_le.mpr hg),matrix_spec,spectral_projector,
    add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,upperProjector_idempotent,
    ← add_smul,← Complex.ofReal_add,add_sub_cancel]

theorem unit_column (H : Code) (hg : 64 < H.rad) :
    let v := fun i => upperProjector H.basis i H.columnIndex
    mass (fun i => v i / (Real.sqrt (mass v) : ℂ)) = 1 := by
  intro v
  have hv : (fun i => v i / (Real.sqrt (mass v) : ℂ)) =
      (fun i => star (H.basis.val 0 i)) := funext (H.normalized_column hg).2.2
  rw [hv]
  have h := congrArg (fun M : Mat Qubit => (M 0 0).re) H.basis.prop.2
  simpa [mass,Matrix.mul_apply,Matrix.star_apply,Complex.mul_conj',← Complex.ofReal_pow] using h

end
end Paper.EffectPrecision.Code
