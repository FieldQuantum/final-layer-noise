import Paper.EffectRotation

/-!
# From approximate effect entries to an implementable measurement

The spectral data and the numerical rotation may be used at different
precisions. A gap of at most eight units at the input scale triggers the
computational basis. The matrix used to compare the full laws always has
the exact eigenvalues of the original channel.
-/
set_option autoImplicit false
namespace Paper.EffectPrecision
open Finset Matrix Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.RotationTable
namespace Code
noncomputable section

variable {H : Code} {M : QubitChannel} {k : ℕ}

theorem matrix_entries (H : Code) (k : ℕ) :
    H.matrix k = herm (H.a/(2:ℝ)^k) (H.b/(2:ℝ)^k)
      ⟨H.x/(2:ℝ)^k,H.y/(2:ℝ)^k⟩ := by
  unfold matrix raw
  generalize (2:ℝ)^k = u
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [herm,off,Complex.mul_re,Complex.mul_im,div_eq_mul_inv,← Complex.ofReal_inv,
      ← Complex.ofReal_intCast] <;> ring

theorem diag_real (M : QubitChannel) (i : Qubit) : (effect0 M i i).im = 0 := by
  have e := congrArg Complex.im ((effect0_isHermitian M).apply i i)
  simp only [Complex.star_def, Complex.conj_im] at e
  linarith

theorem diag_bound {u : ℝ} (i : Qubit) :
    ‖effect0 M i i - (u : ℂ)‖ ≤ |(effect0 M i i).re - u| := by
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
    rw [Complex.sub_re, Complex.sub_im, diag_real, Complex.ofReal_im, Complex.ofReal_re]
    simp)

theorem Valid.entries (h : H.Valid M k) (i j : Qubit) :
    ‖effect0 M i j - H.matrix k i j‖ ≤ 2/(2:ℝ)^k := by
  have hg : 1/(2:ℝ)^k ≤ 2/(2:ℝ)^k :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hx : ‖effect0 M 0 1 - H.matrix k 0 1‖ ≤ 2/(2:ℝ)^k := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [matrix_entries]
    change |_ - H.x / (2:ℝ)^k| + |_ - H.y / (2:ℝ)^k| ≤ _
    exact (add_le_add h.re h.im).trans_eq (by ring)
  fin_cases i <;> fin_cases j
  · rw [matrix_entries]
    exact (diag_bound 0).trans (h.tl.trans hg)
  · exact hx
  · have he : H.matrix k 1 0 = star (H.matrix k 0 1) := by rw [matrix_entries]; rfl
    change ‖effect0 M 1 0 - H.matrix k 1 0‖ ≤ _
    rw [← (effect0_isHermitian M).apply 1 0, he, ← star_sub, norm_star]
    exact hx
  · rw [matrix_entries]
    exact (diag_bound 1).trans (h.br.trans hg)

theorem Valid.close (h : H.Valid M k) :
    Close (effect0 M) (spectral H.basisExact (H.plus / 2^k) (H.minus / 2^k)) (4 / 2^k) := by
  rw [← H.matrix_spec, show (4:ℝ)/2^k = 2*(2/2^k) by ring]
  exact entry_bound (by positivity) h.entries

theorem Valid.basis (h : H.Valid M k) :
    Close (effect0 M) (spectral H.basis (lamHi M) (lamLo M)) (16 / 2^k) := by
  have hc := h.close
  have hs : H.minus / 2^k ≤ H.plus / 2^k :=
    div_le_div_of_nonneg_right H.sorted (by positivity)
  unfold Code.basis
  split
  · have hq : (4:ℝ) / 2^k = (16 / 2^k)/4 := by ring
    rw [hq] at hc
    exact small_gap M hc hs ((H.small_iff k).mp ‹_›) 1
  · exact (compare M hc hs).2.2.mono (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem Valid.spectrum (h : H.Valid M k) :
    |(H.high:ℝ)/2^k - lamHi M| ≤ 8/2^k ∧ |(H.low:ℝ)/2^k - lamLo M| ≤ 8/2^k := by
  obtain ⟨ha,hb,_⟩ := compare M h.close (div_le_div_of_nonneg_right H.sorted (by positivity))
  have step (q u t : ℝ) (hq : |q-u| ≤ 1) (ht : |t-u/2^k| ≤ 4/2^k) :
      |q/2^k-t| ≤ 8/2^k := by
    refine (abs_sub_le _ (u/2^k) _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^k), abs_sub_comm (u / 2^k) t]
    exact (add_le_add (div_le_div_of_nonneg_right hq (by positivity)) ht).trans
      (by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
  exact ⟨step _ _ _ H.rounded_spec.1 ha, step _ _ _ H.rounded_spec.2 hb⟩

end
end Code
end Paper.EffectPrecision
