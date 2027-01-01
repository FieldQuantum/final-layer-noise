import Paper.EffectRayleigh
import Paper.WalshProductSpectrum

/-!
# S7 operator norm statements

For two Hermitian qubit matrices, the quadratic-form inequality
used by the sampler is equivalent to the operator-norm bound.
This gives literal norm versions of the perturbation estimates.
-/
set_option autoImplicit false
namespace Paper.EffectPrecision
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open scoped Matrix.L2OpNorm InnerProductSpace
noncomputable section

variable {A H : Mat Qubit} {δ ν : ℝ}

theorem quad_dot (A : Mat Qubit) (v : Vec) :
    quadForm A v = (star v) ⬝ᵥ (A *ᵥ v) := by
  simp only [quadForm,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,mul_assoc]

theorem quad_difference (A H : Mat Qubit) (v : Vec) :
    quadForm (A-H) v = quadForm A v - quadForm H v := by
  simp only [quadForm,Matrix.sub_apply,mul_sub,sub_mul,sum_sub_distrib]

theorem close_of_norm (h : ‖A-H‖ ≤ δ) : Close A H δ := by
  intro v
  rw [← Complex.sub_re,← quad_difference,quad_dot]
  let x := (EuclideanSpace.equiv Qubit ℂ).symm v
  let y := (EuclideanSpace.equiv Qubit ℂ).symm ((A-H) *ᵥ v)
  have him : star v ⬝ᵥ ((A-H) *ᵥ v) = ⟪x,y⟫_ℂ := by
    rw [dotProduct_comm]
    exact (EuclideanSpace.inner_eq_star_dotProduct x y).symm
  have hm : mass v = ‖x‖^2 := (PiLp.norm_sq_eq_of_L2 _ x).symm
  have hy : ‖y‖ ≤ δ * ‖x‖ :=
    ((A-H).l2_opNorm_mulVec x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [him, hm]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left hy (norm_nonneg x)).trans_eq (by ring)

theorem diagonal_bound (d : Qubit → ℂ) (hd : ∀ i, ‖d i‖ ≤ δ) :
    ‖diagonal d‖ ≤ δ := by
  have hp := (norm_nonneg (d 0)).trans (hd 0)
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hp fun v => ?_
  let y := (EuclideanSpace.equiv Qubit ℂ).symm (diagonal d *ᵥ v)
  change ‖y‖ ≤ δ * ‖v‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  change ‖(diagonal d *ᵥ v) i‖ ^ 2 ≤ _
  rw [mulVec_diagonal, norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) _) (sq_nonneg _)

theorem Close.norm (h : Close A H δ) (ha : A.IsHermitian) (hh : H.IsHermitian) :
    ‖A-H‖ ≤ δ := by
  have hp := ha.sub hh
  let U := hp.eigenvectorUnitary
  let D := diagonal (fun i => (hp.eigenvalues i : ℂ))
  have he : A-H = U.val * D * star U.val := hp.spectral_theorem
  rw [he, CStarRing.norm_mul_mem_unitary _ (unitary.star_mem U.prop),
    CStarRing.norm_mem_unitary_mul _ U.prop]
  refine diagonal_bound _ fun i => ?_
  let v := hp.eigenvectorBasis i
  have hm : mass v = 1 := by
    change (∑ j, ‖v j‖^2) = 1
    rw [← PiLp.norm_sq_eq_of_L2,hp.eigenvectorBasis.orthonormal.1,one_pow]
  have hb := h v
  rw [← Complex.sub_re,←quad_difference,quad_dot,hm,mul_one] at hb
  rw [Complex.norm_real,Real.norm_eq_abs,hp.eigenvalues_eq]
  exact hb

theorem norm_iff_close (ha : A.IsHermitian) (hh : H.IsHermitian) :
    ‖A-H‖ ≤ δ ↔ Close A H δ :=
  ⟨close_of_norm,fun h => h.norm ha hh⟩

variable {W V : Gate Qubit} {a b c e : ℝ}

theorem spectral_hermitian (W : Gate Qubit) (a b : ℝ) : (spectral W a b).IsHermitian := by
  have hd : star (diagonal ![(a:ℂ),(b:ℂ)]) = diagonal ![(a:ℂ),(b:ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply,diagonal_apply]
  change star (spectral W a b) = _
  rw [spectral, Matrix.star_mul,Matrix.star_mul,hd,star_star,Matrix.mul_assoc]

theorem weyl_norm (hab : b ≤ a) (hce : e ≤ c) :
    |a-c| ≤ ‖spectral W a b - spectral V c e‖ ∧
    |b-e| ≤ ‖spectral W a b - spectral V c e‖ :=
  weyl (close_of_norm le_rfl) hab hce

theorem midpoint_distance (W : Gate Qubit) (hab : b ≤ a) :
    ‖spectral W a b - (((a+b)/2 : ℝ) : ℂ) • (1 : Mat Qubit)‖ ≤ (a-b)/2 := by
  let t := (a+b)/2
  have ht : spectral W t t = (t:ℂ) • (1 : Mat Qubit) := by
    have hd : diagonal ![(t:ℂ),(t:ℂ)] = (t:ℂ) • (1 : Mat Qubit) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonal_apply,Matrix.one_apply]
    rw [spectral,hd,Matrix.mul_smul,Matrix.mul_one,smul_mul_assoc,W.prop.1]
  change ‖spectral W a b - (t:ℂ) • (1 : Mat Qubit)‖ ≤ _
  rw [← ht]
  apply Close.norm _ (spectral_hermitian _ _ _) (spectral_hermitian _ _ _)
  apply same_basis <;> unfold t <;> rw [abs_le] <;> constructor <;> linarith

theorem small_norm (M : QubitChannel) (h : ‖effect0 M - spectral W c e‖ ≤ ν/4)
    (hce : e ≤ c) (hsmall : c-e ≤ ν/2) (V : Gate Qubit) :
    lamHi M - lamLo M ≤ ν ∧
    ‖spectral V (lamHi M) (lamLo M) - effect0 M‖ ≤ ν := by
  have hc := close_of_norm h
  obtain ⟨ha,hb,_⟩ := compare M hc hce
  refine ⟨by linarith [(abs_le.mp ha).2,(abs_le.mp hb).1],?_⟩
  rw [norm_sub_rev]
  exact (small_gap M hc hce hsmall V).norm (effect0_isHermitian M)
    (spectral_hermitian V _ _)

theorem separated_norm (M : QubitChannel) (h : ‖effect0 M - spectral W c e‖ ≤ ν/4)
    (hce : e ≤ c) :
    ‖spectral W (lamHi M) (lamLo M) - effect0 M‖ ≤
      max |lamHi M - c| |lamLo M - e| + ‖spectral W c e - effect0 M‖ ∧
    max |lamHi M - c| |lamLo M - e| + ‖spectral W c e - effect0 M‖ ≤ ν/2 := by
  obtain ⟨ha,hb,_⟩ := compare M (close_of_norm h) hce
  constructor
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (spectral W c e) _).trans
      (add_le_add ((same_basis W (le_max_left _ _) (le_max_right _ _)).norm
        (spectral_hermitian _ _ _) (spectral_hermitian _ _ _)) le_rfl)
  · rw [norm_sub_rev]
    linarith [max_le ha hb]

end
end Paper.EffectPrecision
