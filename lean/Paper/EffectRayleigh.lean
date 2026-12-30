import Paper.EffectPrecision

/-!
# Entry errors and basis selection

All estimates are uniform over the input state, including unnormalized
conditional states that arise when the rest of the register is measured.
-/
set_option autoImplicit false
namespace Paper.EffectPrecision
open Finset Matrix Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete
noncomputable section

variable {A H : Mat Qubit} {W V : Gate Qubit} {a b c e δ ν : ℝ}

theorem entry_bound (hδ : 0 ≤ δ) (h : ∀ i j, ‖A i j - H i j‖ ≤ δ) :
    Close A H (2*δ) := by
  intro v
  rw [← Complex.sub_re, quadForm, quadForm, ← sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ i, ∑ j, ‖v i‖ * δ * ‖v j‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := by
      simp only [mass, Fin.sum_univ_two]
      nlinarith [mul_nonneg hδ (sq_nonneg (‖v 0‖ - ‖v 1‖))]

/-- The small-gap branch in S7 may choose any fixed rotation. -/
theorem small_gap (M : QubitChannel) (h : Close (effect0 M) (spectral W c e) (ν/4))
    (hce : e ≤ c) (hsmall : c-e ≤ ν/2) (V : Gate Qubit) :
    Close (effect0 M) (spectral V (lamHi M) (lamLo M)) ν := by
  obtain ⟨ha,hb,_⟩ := compare M h hce
  have hg : lamHi M - lamLo M ≤ ν := by linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]
  rw [original M]
  exact (arbitrary_basis _ _ (lam_bounds M).2.1).mono hg

/-- For a non-small gap the eigenbasis of H pays at most ν/2. -/
theorem separated (M : QubitChannel) (h : Close (effect0 M) (spectral W c e) (ν/4))
    (hce : e ≤ c) :
    Close (effect0 M) (spectral W (lamHi M) (lamLo M)) (ν/2) :=
  (compare M h hce).2.2.mono (by linarith)

end
end Paper.EffectPrecision
