import FinalLayer.Records

/-!
# S4. Partial averages on the product of independent axes
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {m : ℕ} {A : AxisLaw μ} {g h : Cube m α → ℝ}

theorem affine_add (hg : AffineAxes A g) (hh : AffineAxes A h) :
    AffineAxes A (fun x => g x + h x) := by
  obtain ⟨M,hM⟩ := hg.bound
  obtain ⟨N,hN⟩ := hh.bound
  refine ⟨hg.meas.add hh.meas,⟨M+N,fun x =>
    (abs_add_le _ _).trans (add_le_add (hM x) (hN x))⟩,?_⟩
  intro i x
  obtain ⟨a,b,h₁⟩ := hg.affine i x
  obtain ⟨c,d,h₂⟩ := hh.affine i x
  refine ⟨a+c,b+d,fun v => ?_⟩
  simp only [h₁,h₂,dot3,Pi.add_apply,add_mul,sum_add_distrib]
  ring

theorem affine_smul (hg : AffineAxes A g) (c : ℝ) :
    AffineAxes A (fun x => c * g x) := by
  simpa only [div_inv_eq_mul,mul_comm] using affine_div hg c⁻¹

theorem affine_sub (hg : AffineAxes A g) (hh : AffineAxes A h) :
    AffineAxes A (fun x => g x - h x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using affine_add hg (affine_smul hh (-1))

theorem flip_commute {i j : Fin m} (hij : i ≠ j) (x : Cube m α) (v : α) :
    flipAt A i (Function.update x j v) = Function.update (flipAt A i x) j v := by
  unfold flipAt
  rw [Function.update_of_ne hij]
  funext k
  by_cases hki : k = i
  · subst k
    simp [hij]
  · simp only [Function.update_of_ne hki]
    by_cases hkj : k = j
    · subst k; simp
    · rw [Function.update_of_ne hkj,Function.update_of_ne hkj,Function.update_of_ne hki]

variable [IsProbabilityMeasure μ]

theorem affine_midpoint (hg : AffineAxes A g) (i : Fin m) :
    AffineAxes A (midpoint A g i) := by
  obtain ⟨M,hM⟩ := hg.bound
  refine ⟨midpoint_meas hg i,⟨M,?_⟩,?_⟩
  · intro x
    rw [FinalLayer.midpoint,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [abs_add_le (g x) (g (flipAt A i x)),hM x,hM (flipAt A i x)]
  · intro j x
    by_cases hij : i = j
    · subst j
      exact ⟨midpoint A g i x,0,fun v => by simp [midpoint_update hg,dot3]⟩
    obtain ⟨a,b,h₁⟩ := hg.affine j x
    obtain ⟨c,d,h₂⟩ := hg.affine j (flipAt A i x)
    refine ⟨(a+c)/2,fun k => (b k+d k)/2,fun v => ?_⟩
    simp only [FinalLayer.midpoint,flip_commute hij,h₁,h₂,dot3,div_mul_eq_mul_div,← sum_div,
      add_mul,sum_add_distrib]
    ring

theorem slice_integrable (hg : AffineAxes A g) (i : Fin m) (x : Cube m α) :
    Integrable (fun u => g (Function.update x i u)) μ := by
  obtain ⟨M,hM⟩ := hg.bound
  exact bounded_int (hg.meas.comp (update_meas i x)) (B := M) (fun _ => hM _)

theorem axis_average (hg : AffineAxes A g) (i : Fin m) (x : Cube m α) :
    (∫ u, g (Function.update x i u) ∂μ) = midpoint A g i x := by
  let f := fun u => g (Function.update x i u)
  have hf : Integrable f μ := slice_integrable hg i x
  have hf' : Measurable f := hg.meas.comp (update_meas i x)
  have ha : Integrable (fun u => f (A.flip u)) μ := (A.symmetric.integrable_comp hf.aestronglyMeasurable).mpr hf
  have he (u : α) : f u + f (A.flip u) = 2 * midpoint A g i x := by
    rw [← midpoint_update hg i x u]
    simp only [f,FinalLayer.midpoint,flipAt,Function.update_self,Function.update_idem]
    ring
  have ht := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall he)
  rw [integral_add hf ha,map_mean A.symmetric hf'] at ht
  change (∫ u, f u ∂μ) = _
  rw [integral_const,show μ.real Set.univ = 1 by simp,one_smul] at ht
  linarith

theorem midpoint_mean (hg : AffineAxes A g) (i : Fin m) :
    (∫ x, midpoint A g i x ∂axes μ m) = ∫ x, g x ∂axes μ m := by
  rw [integrate_refresh μ i hg.meas (affine_integrable hg)]
  simp_rw [axis_average hg]

omit [IsProbabilityMeasure μ] in
theorem midpoint_commute (A : AxisLaw μ) (g : Cube m α → ℝ) (i j : Fin m) :
    midpoint A (midpoint A g j) i = midpoint A (midpoint A g i) j := by
  by_cases h : i = j
  · subst i
    rfl
  funext x
  have hflip : flipAt A i (flipAt A j x) = flipAt A j (flipAt A i x) := by
    rw [show flipAt A j x = Function.update x j (A.flip (x j)) from rfl,
      flip_commute h]
    simp only [flipAt,Function.update_of_ne (Ne.symm h)]
  simp only [FinalLayer.midpoint,hflip]
  ring

def projectList (A : AxisLaw μ) (g : Cube m α → ℝ) : List (Fin m) → Cube m α → ℝ
  | [] => g
  | i :: R => midpoint A (projectList A g R) i

def project (A : AxisLaw μ) (g : Cube m α → ℝ) (R : Finset (Fin m)) :=
  projectList A g R.toList

omit [IsProbabilityMeasure μ] in
theorem projectList_perm {I J : List (Fin m)} (h : I.Perm J) :
    projectList A g I = projectList A g J := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [projectList,ih]
  | swap i j l => exact midpoint_commute _ _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [IsProbabilityMeasure μ] in
theorem project_insert {R : Finset (Fin m)} {i : Fin m} (hi : i ∉ R) :
    project A g (insert i R) = midpoint A (project A g R) i := by
  unfold project
  exact projectList_perm (Finset.toList_insert hi)

omit [IsProbabilityMeasure μ] in
theorem project_empty : project A g ∅ = g := by
  simp [project,projectList]

theorem affine_project (hg : AffineAxes A g) (R : Finset (Fin m)) :
    AffineAxes A (project A g R) := by
  induction R using Finset.induction with
  | empty => rwa [project_empty]
  | @insert i R hi ih =>
      rw [project_insert hi]
      exact affine_midpoint ih i

end
end Paper.ReviewMaskavg
