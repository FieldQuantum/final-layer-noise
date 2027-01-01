import Paper.EmpiricalPatch

/-!
# SM S9. The analytical patch gates

A single common two by two unitary block describes the phased half
rotations and the one-excitation sector of the five-parameter fSim gate.
The parameters here are arbitrary real numbers. Calibration estimates
and the numerical precision of a replay are separate empirical issues.
-/

set_option autoImplicit false
namespace Paper.Empirical.Device

open FinalLayer Paper.Circuit
noncomputable section

def phase (t : ℝ) := Complex.exp ((t : ℂ)*Complex.I)

theorem phase_star (t : ℝ) : star (phase t) = phase (-t) := by
  simp [phase,Complex.star_def,← Complex.exp_conj]

theorem phase_mul (t u : ℝ) : phase t * phase u = phase (t+u) := by
  simp [phase,← Complex.exp_add,add_mul]

theorem phase_unit (t : ℝ) : star (phase t) * phase t = 1 := by
  rw [phase_star,phase_mul,neg_add_cancel]
  simp [phase]

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem phase_cross (p m o : ℝ) :
    star (phase (p+m)) * phase (p-o) = star (phase (p+o)) * phase (p-m) := by
  rw [phase_star,phase_star,phase_mul,phase_mul]
  congr 1
  ring

def sector (c s p m o : ℝ) : Mat Qubit :=
  !![phase (p+m) * c, phase (p-o) * (-Complex.I * s);
     phase (p+o) * (-Complex.I * s), phase (p-m) * c]

private theorem weighted_diag (a : ℝ) (z : ℂ) :
    star (phase a * z) * (phase a * z) = star z * z := by
  rw [StarMul.star_mul,mul_assoc,← mul_assoc (star (phase a)),phase_unit,one_mul]

private theorem norm_real (c : ℝ) : star (c : ℂ) * (c : ℂ) = ((c^2 : ℝ) : ℂ) := by
  simp [Complex.star_def,sq]

private theorem norm_imag (s : ℝ) :
    star (-Complex.I * (s : ℂ)) * (-Complex.I * (s : ℂ)) = ((s^2 : ℝ) : ℂ) := by
  simp [Complex.star_def]
  ring_nf
  simp [Complex.I_sq]

private theorem orthogonal (c s p m o : ℝ) :
    star (phase (p+m) * c) * (phase (p-o) * (-Complex.I * s)) +
      star (phase (p+o) * (-Complex.I * s)) * (phase (p-m) * c) = 0 := by
  have hi : star (-Complex.I * (s : ℂ)) = (s : ℂ) * Complex.I := by
    simp [Complex.star_def,mul_comm]
  rw [StarMul.star_mul,StarMul.star_mul,hi,
    show star (c : ℂ) = (c : ℂ) by simp [Complex.star_def]]
  linear_combination (-Complex.I * c * s) * phase_cross p m o

private theorem sector_star (c s p m o : ℝ) (h : c^2 + s^2 = 1) :
    star (sector c s p m o) * sector c s p m o = 1 := by
  have hc : ((c^2 : ℝ) : ℂ) + ((s^2 : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_add,h]; simp
  have d (a b : ℝ) :
      star (phase a * c) * (phase a * c) +
        star (phase b * (-Complex.I * s)) * (phase b * (-Complex.I * s)) = 1 := by
    rw [weighted_diag,weighted_diag,norm_real,norm_imag,hc]
  have rev (a b c d : ℂ) (h : star a * b + star c * d = 0) :
      star b * a + star d * c = 0 := by
    simpa only [star_add,StarMul.star_mul,star_star,star_zero] using congrArg star h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,sector,Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  · exact d (p+m) (p+o)
  · rw [if_neg (by decide)]
    exact orthogonal c s p m o
  · rw [if_neg (by decide)]
    exact rev _ _ _ _ (orthogonal c s p m o)
  · rw [if_true,add_comm]
    exact d (p-m) (p-o)

def block (c s p m o : ℝ) (h : c^2 + s^2 = 1) : Gate Qubit :=
  ⟨sector c s p m o, unitary.mem_iff.mpr
    ⟨sector_star c s p m o h,Matrix.mul_eq_one_comm.mp (sector_star c s p m o h)⟩⟩

def half (t : ℝ) : Gate Qubit :=
  block (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ 0 0 (Real.pi * t) (by
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num)

theorem half_formula (t : ℝ) :
    let u := phase (Real.pi * t)
    (half t).val = (Real.sqrt 2 : ℂ)⁻¹ •
      !![1,-Complex.I * star u; -Complex.I * u,1] := by
  intro u
  have h₀ : phase 0 = 1 := by simp [phase]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [half,block,sector,h₀,u,phase_star] <;> ring

/-- The one-excitation coordinates are ordered as 01 and 10. -/
def sectorLift (B : Mat Qubit) (t : ℝ) : Mat EdgeSpace :=
  Matrix.of fun i j =>
    if i.1 = i.2 then if i = j then if i.1 = 0 then 1 else phase t else 0
    else if j.1 = j.2 then 0 else B i.1 j.1

theorem star_lift (U : Gate Qubit) (t : ℝ) :
    star (sectorLift U.val t) * sectorLift U.val t = 1 := by
  have h (i j : Qubit) := congrArg (fun M : Mat Qubit => M i j) (unitary.mem_iff.mp U.prop).1
  have hu := phase_unit t
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Matrix.mul_apply,Matrix.star_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      sectorLift,Matrix.one_apply]
  all_goals try rw [if_neg (by decide)]
  · simpa [Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two] using h 0 0
  · simpa [Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two] using h 0 1
  · simpa [Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two] using h 1 0
  · simpa [Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two] using h 1 1
  · simpa using hu

def lift (U : Gate Qubit) (t : ℝ) : Gate EdgeSpace :=
  ⟨sectorLift U.val t, unitary.mem_iff.mpr
    ⟨star_lift U t,Matrix.mul_eq_one_comm.mp (star_lift U t)⟩⟩

def fSim (θ φ p m o : ℝ) : Gate EdgeSpace :=
  lift (block (Real.cos θ) (Real.sin θ) p m o
    (by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ)) (2*p-φ)

theorem fSim_formula (θ φ p m o : ℝ) :
    (fSim θ φ p m o).val = sectorLift
      !![phase (p+m) * Real.cos θ,phase (p-o) * (-Complex.I * Real.sin θ);
         phase (p+o) * (-Complex.I * Real.sin θ),phase (p-m) * Real.cos θ]
      (2*p-φ) := rfl

end
end Paper.Empirical.Device
