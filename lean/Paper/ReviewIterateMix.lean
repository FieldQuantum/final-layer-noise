import Paper.HaarMeasure

/-!
# Two-output rotations for the ideal XEB reference

A balanced rotation on a chosen pair of output coordinates suffices to
compute the collision probability of a Haar column. Both the real and
the imaginary rotation are realized here as full unitary matrices.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.XEB

open FinalLayer
noncomputable section

def c : ℂ := ↑(Real.sqrt (1/2))

def phase (b : Bool) : ℂ := if b then Complex.I else 1

private theorem phase_norm (b : Bool) : phase b * star (phase b) = 1 := by
  cases b <;> simp [phase, Complex.star_def, Complex.I_mul_I]

private theorem c_sq : c*c = 1/2 := by
  rw [c,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem c_star : star c = c := by simp [c]

variable {D : Type} [Fintype D] [DecidableEq D] (i j : D)

def mix (b : Bool) : Mat D := Matrix.of fun y k =>
  if y = i then c * ((1 : Mat D) i k + phase b * (1 : Mat D) j k)
  else if y = j then c * ((1 : Mat D) i k - phase b * (1 : Mat D) j k)
  else (1 : Mat D) y k

theorem mix_top (b : Bool) (A : Mat D) (k : D) :
    (mix i j b * A) i k = c * (A i k + phase b * A j k) := by
  simp [Matrix.mul_apply,mix,Matrix.one_apply,mul_assoc,add_mul,← Finset.mul_sum,Finset.sum_add_distrib]

variable {i j}
theorem mix_bottom (h : i ≠ j) (b : Bool) (A : Mat D) (k : D) :
    (mix i j b * A) j k = c * (A i k - phase b * A j k) := by
  simp [Matrix.mul_apply,mix,h.symm,Matrix.one_apply,mul_assoc,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib]

private theorem mix_other {y : D} (hy : y ≠ i) (hz : y ≠ j)
    (b : Bool) (A : Mat D) (k : D) : (mix i j b * A) y k = A y k := by
  simp [Matrix.mul_apply,mix,hy,hz,Matrix.one_apply]

private theorem unit (h : i ≠ j) (b : Bool) :
    mix i j b * star (mix i j b) = 1 := by
  have hh : phase b * c * starRingEnd ℂ (phase b) = c := by
    rw [mul_comm (phase b),mul_assoc]
    exact (congrArg (c * ·) (phase_norm b)).trans (mul_one c)
  ext y k
  by_cases hy : y = i
  · subst y
    rw [mix_top]
    by_cases hk : k = i
    · subst k
      norm_num [Matrix.star_apply,mix,Matrix.one_apply,h,h.symm,c_star,← mul_assoc (phase b),
        hh,mul_add,c_sq]
    by_cases h' : k = j
    · subst k
      norm_num [Matrix.star_apply,mix,Matrix.one_apply,h,h.symm,c_star,← mul_assoc (phase b),
        hh,mul_add,c_sq]
    simp [Matrix.star_apply,mix,Matrix.one_apply,hk,h',Ne.symm hk]
  by_cases hz : y = j
  · subst y
    rw [mix_bottom h]
    by_cases hk : k = i
    · subst k
      norm_num [Matrix.star_apply,mix,Matrix.one_apply,h,h.symm,c_star,← mul_assoc (phase b),
        hh,mul_add,c_sq]
    by_cases h' : k = j
    · subst k
      norm_num [Matrix.star_apply,mix,Matrix.one_apply,h,h.symm,c_star,← mul_assoc (phase b),
        hh,mul_add,c_sq]
    simp [Matrix.star_apply,mix,Matrix.one_apply,hk,h',Ne.symm h']
  rw [mix_other hy hz,Matrix.star_apply]
  by_cases hk : k = i
  · subst k
    simp [mix,Matrix.one_apply,hy,hz,Ne.symm hy,Ne.symm hz]
  by_cases h' : k = j
  · subst k
    simp [mix,Matrix.one_apply,hy,hz,Ne.symm hy,Ne.symm hz,h.symm]
  by_cases hyk : y = k <;> simp [mix,Matrix.one_apply,hk,h',hyk,eq_comm,Ne.symm hk,Ne.symm h']

def rotate (h : i ≠ j) (b : Bool) : Gate D :=
  ⟨mix i j b,Matrix.mem_unitaryGroup_iff.mpr (unit h b)⟩

private theorem scaled (z : ℂ) : (‖c*z‖^2)^2 = Complex.normSq z ^ 2 / 4 := by
  have h : ‖c‖^2 = 1/2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,c,Complex.ofReal_re,Complex.ofReal_im,
      Real.mul_self_sqrt (by norm_num),zero_mul,add_zero]
  rw [norm_mul,mul_pow,h,← Complex.normSq_eq_norm_sq]
  ring

theorem two_bases (a b : ℂ) :
    ((‖c*(a+b)‖^2)^2 + (‖c*(a-b)‖^2)^2) +
      ((‖c*(a+Complex.I*b)‖^2)^2 + (‖c*(a-Complex.I*b)‖^2)^2) =
    ((‖a‖^2)^2 + (‖b‖^2)^2) + 4 * (‖a‖^2 * ‖b‖^2) := by
  simp only [scaled]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,Complex.add_re,
    Complex.sub_re, Complex.add_im,Complex.sub_im, Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im]
  ring

end
end Paper.ReviewIterate.XEB
