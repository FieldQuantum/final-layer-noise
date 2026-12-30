import Paper.ShellJointStop
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Shape of the continuous inverse population and the scaled stopping bound. -/
set_option autoImplicit false
namespace Paper.ShellJoint.Stopping
open Real Paper.DepthGeometry
noncomputable section

/-- The inverse population extended to nonnegative real counts. -/
def inverse (ℓ k : ℝ) :=
  2*(ℓ-3)*(√((ℓ-3)^2 + k) - (ℓ-3))

theorem inverse_nat (ℓ k : ℕ) : inverse ℓ k = inverseCount ℓ k := rfl

theorem inverse_strictMono {ℓ : ℝ} (hℓ : 3 < ℓ) :
    StrictMonoOn (inverse ℓ) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hp : 0 < ℓ - 3 := sub_pos.mpr hℓ
  have hx' : 0 ≤ x := hx
  have hi : (ℓ-3)^2 + x < (ℓ-3)^2 + y := by linarith only [hxy]
  have hr := sqrt_lt_sqrt (by positivity) hi
  unfold inverse
  apply mul_lt_mul_of_pos_left _ (by positivity)
  linarith only [hr]

theorem inverse_strictConcave {ℓ : ℝ} (hℓ : 3 < ℓ) :
    StrictConcaveOn ℝ (Set.Ici 0) (inverse ℓ) := by
  refine ⟨convex_Ici 0,?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h₁ : (ℓ-3)^2+x ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr (add_nonneg (sq_nonneg _) (Set.mem_Ici.mp hx))
  have h₂ : (ℓ-3)^2+y ∈ Set.Ici (0:ℝ) := Set.mem_Ici.mpr (add_nonneg (sq_nonneg _) (Set.mem_Ici.mp hy))
  have h := strictConcaveOn_sqrt.2 h₁ h₂ (fun he => hxy (add_left_cancel he)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have he : a*((ℓ-3)^2+x) + b*((ℓ-3)^2+y) = (ℓ-3)^2 + (a*x + b*y) := by
    linarith only [congrArg (fun t => t*(ℓ-3)^2) hab]
  rw [he] at h
  have ht := mul_lt_mul_of_pos_left h (by linarith : 0 < 2*(ℓ-3))
  unfold inverse
  linarith only [ht, congrArg (fun t => t*(ℓ-3)^2) hab]

/-- The decreasing function used after rescaling all the logarithmic widths. -/
theorem budget_strictAnti :
    StrictAntiOn (fun x : ℝ => (48252/1000 + 4*log x/(32/100))/√x) (Set.Ici 1) := by
  intro x hx y _ hxy
  change 1 ≤ x at hx
  have hx' : 0 < x := by linarith
  have hy' := hx'.trans hxy
  have h₁ : 0 < √x := sqrt_pos_of_pos hx'
  have h₂ : 0 < √y := sqrt_pos_of_pos hy'
  have hd := sqrt_lt_sqrt hx'.le hxy
  have h := log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [log_div h₂.ne' h₁.ne',log_sqrt hy'.le,log_sqrt hx'.le] at h
  have hh := mul_le_mul_of_nonneg_right h h₁.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h₁.ne'] at hh
  rw [div_lt_div_iff₀ h₂ h₁]
  linarith only [hh,hd,mul_le_mul_of_nonneg_right hd.le (log_nonneg hx)]

end
end Paper.ShellJoint.Stopping
