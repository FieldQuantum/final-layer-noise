import Paper.EffectRayleigh

/-!
# A stable two-by-two eigensystem

For the larger diagonal entry in position zero, the first row is
(g + a - b, 2z) divided by its length. Here g is the nonnegative
spectral gap. Exchanging the input wires handles the opposite ordering.
The scalar case never evaluates a normalized zero column.
-/
set_option autoImplicit false
namespace Paper.EffectPrecision
open Finset Matrix Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete
noncomputable section

def herm (a b : ℝ) (z : ℂ) : Mat Qubit :=
  !![(a : ℂ), z; star z, (b : ℂ)]

def frame (p q : ℂ) : Mat Qubit := !![p, q; -star q, star p]

theorem frame_unitary (p q : ℂ) (h : ‖p‖^2 + ‖q‖^2 = 1) :
    frame p q ∈ unitary (Mat Qubit) := by
  have h1 : p * star p + q * star q = 1 := by
    simp only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_add, h, Complex.ofReal_one]
  simp only [Complex.star_def] at h1
  rw [unitary.mem_iff]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
    first | ring1 | linear_combination h1

variable {a b g u m : ℝ} {z : ℂ}

theorem length_normalizes (hm : 0 < m) (hs : m^2 = u^2 + 4*‖z‖^2) :
    ‖(u : ℂ) / m‖ ^ 2 + ‖2*z / (m : ℂ)‖ ^ 2 = 1 := by
  simp only [_root_.norm_div, _root_.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
    show ‖(2:ℂ)‖ = 2 by norm_num, div_pow, sq_abs, mul_pow, ← add_div]
  rw [div_eq_iff (pow_ne_zero 2 hm.ne'), hs]
  ring

def turn (u : ℝ) (z : ℂ) (m : ℝ) (hm : 0 < m) (hs : m^2 = u^2 + 4*‖z‖^2) :
    Gate Qubit :=
  ⟨_, frame_unitary _ _ (length_normalizes hm hs)⟩

/-- The unnormalized eigenvector relation uses only the squared gap. -/
theorem frame_intertwines (hm : 0 < m) (hg : g^2 = (a-b)^2 + 4*‖z‖^2) :
    frame (((g+a-b : ℝ) : ℂ) / m) (2*z/m) * herm a b z =
      diagonal ![(((a+b+g)/2 : ℝ) : ℂ), (((a+b-g)/2 : ℝ) : ℂ)] *
        frame (((g+a-b : ℝ) : ℂ) / m) (2*z/m) := by
  have hgz : (g:ℂ)^2 = ((a:ℂ)-b)^2 + 4*(z*star z) := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    exact_mod_cast hg
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Complex.star_def] at hgz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [herm, frame, diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp
  all_goals ring_nf
  all_goals
    rw [hgz]
    ring

theorem turn_spec (hm : 0 < m) (hs : m^2 = u^2 + 4*‖z‖^2)
    (hu : u = g+a-b) (hg : g^2 = (a-b)^2 + 4*‖z‖^2) :
    herm a b z = spectral (turn u z m hm hs) ((a+b+g)/2) ((a+b-g)/2) := by
  subst u
  let U := turn (g+a-b) z m hm hs
  have he : U.val * herm a b z =
      diagonal ![(((a+b+g)/2 : ℝ) : ℂ), (((a+b-g)/2 : ℝ) : ℂ)] * U.val :=
    frame_intertwines hm hg
  unfold spectral
  rw [mul_assoc, ← he, ← mul_assoc, U.prop.1, one_mul]

theorem flip_spec {W : Gate Qubit} (h : herm b a (star z) = spectral W g u) :
    herm a b z = spectral (W * pauliXGate) g u := by
  have hX : star pauliXGate.val * herm b a (star z) * pauliXGate.val = herm a b z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliXGate, herm, pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  rw [← hX, h]
  simp only [spectral, Submonoid.coe_mul, Matrix.star_mul, mul_assoc]

theorem scalar_spec (a : ℝ) : herm a a 0 = spectral 1 a a := by
  change _ = star (1 : Mat Qubit) * _ * (1 : Mat Qubit)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [herm]

theorem spectral_scale (W : Gate Qubit) (a b D : ℝ) :
    ((D⁻¹ : ℝ) : ℂ) • spectral W a b = spectral W (a/D) (b/D) := by
  have he : ((D⁻¹ : ℝ) : ℂ) • diagonal ![(a : ℂ), (b : ℂ)] =
      diagonal ![((a/D : ℝ) : ℂ), ((b/D : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv, mul_comm]
  rw [spectral, spectral, ← he, Matrix.mul_smul, Matrix.smul_mul]

/-- Picking the larger diagonal gives a projector column of squared length
at least one half, including equality at a tie. -/
theorem pivot_lower (hs : m^2 = u^2 + 4*‖z‖^2) (hu : u = g+a-b)
    (hg : g^2 = (a-b)^2 + 4*‖z‖^2) (h : b ≤ a) (hg' : 0 < g) (hm : 0 < m) :
    1/2 ≤ (u/m)^2 := by
  rw [div_pow, le_div_iff₀ (pow_pos hm 2), hs, hu]
  nlinarith [mul_nonneg hg'.le (sub_nonneg.mpr h), sq_nonneg (a-b)]

end
end Paper.EffectPrecision
