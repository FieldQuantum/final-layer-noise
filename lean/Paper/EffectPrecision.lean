import Paper.Heterogeneous

/-!
# Error bounds for diagonalizing an approximate qubit effect

We compare spectra using Rayleigh quotients, then keep the true spectrum
and replace only its eigenvectors. No lower bound on the eigenvalue gap
of the original effect is assumed.
-/
set_option autoImplicit false
namespace Paper.EffectPrecision
open Finset Matrix Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete
noncomputable section

abbrev Vec := Qubit → ℂ
def mass (v : Vec) : ℝ := ∑ i, ‖v i‖ ^ 2

def spectral (W : Gate Qubit) (a b : ℝ) : Mat Qubit :=
  star W.val * diagonal ![(a : ℂ), (b : ℂ)] * W.val

variable {A H : Mat Qubit} {W V : Gate Qubit} {a b c e δ ν : ℝ}

theorem original (M : QubitChannel) :
    effect0 M = spectral (eigenUnitary M) (lamHi M) (lamLo M) := by
  rw [spectral, ← eigenUnitary_diag_effect0]
  let U := eigenUnitary M
  change _ = star U.val * (U.val * effect0 M * star U.val) * U.val
  simp only [mul_assoc, U.prop.1, mul_one]
  rw [← mul_assoc, U.prop.1, one_mul]

theorem mass_nonneg (v : Vec) : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _

theorem mass_eq (v : Vec) : (quadForm 1 v).re = mass v := by
  unfold quadForm mass
  simp [Fin.sum_univ_two, Complex.star_def, mul_comm, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

theorem mass_rotate (W : Gate Qubit) (v : Vec) : mass (W.val *ᵥ v) = mass v := by
  rw [← mass_eq, ← mass_eq, ← quadForm_conj, mul_one, W.prop.1]

theorem mass_star (W : Gate Qubit) (v : Vec) : mass (star W.val *ᵥ v) = mass v :=
  mass_rotate (star W) v

theorem quad_term (u : ℂ) (a : ℝ) : (star u * (a : ℂ) * u).re = a * ‖u‖^2 := by
  rw [show star u * (a : ℂ) * u = a * (u * star u) by ring, Complex.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem quad (W : Gate Qubit) (a b : ℝ) (v : Vec) :
    (quadForm (spectral W a b) v).re =
      a * ‖(W.val *ᵥ v) 0‖ ^ 2 + b * ‖(W.val *ᵥ v) 1‖ ^ 2 := by
  rw [spectral, quadForm_conj]
  unfold quadForm
  simp only [Fin.sum_univ_two, diagonal_apply, ↓reduceIte, Fin.zero_ne_one,
    show (1 : Qubit) ≠ 0 by decide, mul_zero, zero_mul, add_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.add_re, quad_term]

theorem rayleigh (W : Gate Qubit) (h : b ≤ a) (v : Vec) :
    b * mass v ≤ (quadForm (spectral W a b) v).re ∧
      (quadForm (spectral W a b) v).re ≤ a * mass v := by
  rw [quad, ← mass_rotate W v, mass, Fin.sum_univ_two, mul_add, mul_add]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right h (sq_nonneg _)) le_rfl,
    add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

theorem extremes (W : Gate Qubit) (a b : ℝ) :
    (∃ v, mass v = 1 ∧ (quadForm (spectral W a b) v).re = a) ∧
    (∃ v, mass v = 1 ∧ (quadForm (spectral W a b) v).re = b) := by
  refine ⟨⟨star W.val *ᵥ ![1,0], ?_, ?_⟩, ⟨star W.val *ᵥ ![0,1], ?_, ?_⟩⟩
  all_goals try rw [mass_star]
  all_goals simp [quad, mulVec_mulVec, W.prop.2, one_mulVec,
    show ∀ v, mass v = ‖v 0‖^2 + ‖v 1‖^2 from fun v => Fin.sum_univ_two _]

/-- Operator error in the form used by the sitewise TV perturbation lemma. -/
def Close (A H : Mat Qubit) (δ : ℝ) : Prop :=
  ∀ v : Vec, |(quadForm A v).re - (quadForm H v).re| ≤ δ * mass v

theorem Close.symm (h : Close A H δ) : Close H A δ := by
  intro v
  rw [abs_sub_comm]
  exact h v

theorem Close.mono (h : Close A H δ) (hle : δ ≤ ν) : Close A H ν :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hle (mass_nonneg v))

theorem Close.add {B : Mat Qubit} (h : Close A B δ) (h' : Close B H ν) :
    Close A H (δ + ν) := by
  intro v
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (h v) (h' v))

theorem weyl_one (h : Close (spectral W a b) (spectral V c e) δ)
    (hce : e ≤ c) : a - c ≤ δ ∧ e - b ≤ δ := by
  obtain ⟨⟨v,hv,hv'⟩,⟨w,hw,hw'⟩⟩ := extremes W a b
  have hup := (rayleigh V hce v).2
  have hlo := (rayleigh V hce w).1
  have h1 := (abs_le.mp (h v)).2
  have h2 := (abs_le.mp (h w)).1
  rw [hv] at hup
  rw [hw] at hlo
  rw [hv,hv'] at h1
  rw [hw,hw'] at h2
  constructor <;> linarith

theorem weyl (h : Close (spectral W a b) (spectral V c e) δ)
    (hab : b ≤ a) (hce : e ≤ c) : |a-c| ≤ δ ∧ |b-e| ≤ δ := by
  obtain ⟨h1,h2⟩ := weyl_one h hce
  obtain ⟨h3,h4⟩ := weyl_one h.symm hab
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem same_basis (V : Gate Qubit) (ha : |a-c| ≤ δ) (hb : |b-e| ≤ δ) :
    Close (spectral V a b) (spectral V c e) δ := by
  intro v
  rw [quad, quad, ← mass_rotate V v, mass, Fin.sum_univ_two, mul_add]
  let w := V.val *ᵥ v
  calc
    _ = |(a-c)*‖w 0‖^2 + (b-e)*‖w 1‖^2| := by congr 1; unfold w; ring
    _ ≤ _ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w 0‖)]
        exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w 1‖)]
        exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

theorem arbitrary_basis (W V : Gate Qubit) (hab : b ≤ a) :
    Close (spectral W a b) (spectral V a b) (a-b) := by
  intro v
  obtain ⟨h0,h1⟩ := rayleigh W hab v
  obtain ⟨h2,h3⟩ := rayleigh V hab v
  rw [abs_le]
  constructor <;> linarith

/-- Choosing a basis from the approximate operator changes the measurement
effect by at most twice its error. This covers a scalar input as well. -/
theorem compare (M : QubitChannel) (h : Close (effect0 M) (spectral V c e) δ)
    (hce : e ≤ c) :
    |lamHi M-c| ≤ δ ∧ |lamLo M-e| ≤ δ ∧
    Close (effect0 M) (spectral V (lamHi M) (lamLo M)) (2*δ) := by
  have ho := h
  rw [original M] at ho
  obtain ⟨ha,hb⟩ := weyl ho (lam_bounds M).2.1 hce
  exact ⟨ha,hb,by rw [two_mul]; exact h.add (same_basis V ha hb).symm⟩

end
end Paper.EffectPrecision
