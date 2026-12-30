import Paper.ReviewMaskavgAxes

/-!
# S4. Coordinate averages on arbitrary integrable functions

For general integrable functions the identities of iterated integrals
hold almost everywhere. For separately affine functions this gives the
same operation as the pointwise antipodal formula.
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open MeasureTheory FinalLayer
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {m : ℕ} {g h : Cube m α → ℝ}

theorem update_law (μ : Measure α) [IsProbabilityMeasure μ] (i : Fin m) :
    MeasurePreserving (fun p : Cube m α × α => Function.update p.1 i p.2)
      ((axes μ m).prod μ) (axes μ m) := by
  let f := fun p : Cube m α × α => Function.update p.1 i p.2
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro j
    by_cases e : j = i
    · subst j
      simpa only [f,Function.update_self] using
        (measurable_snd : Measurable fun p : Cube m α × α => p.2)
    simpa only [f,Function.update_of_ne e] using
      ((measurable_pi_apply j).comp (measurable_fst :
        Measurable fun p : Cube m α × α => p.1))
  have he := (MeasurePreserving.id (axes μ m)).prod (eval_law μ i)
  refine ⟨hf,?_⟩
  rw [← he.map_eq,Measure.map_map hf he.measurable]
  exact (refresh_law μ i).map_eq

def axisIntegral (μ : Measure α) (i : Fin m) (g : Cube m α → ℝ) (x : Cube m α) : ℝ :=
  ∫ u, g (Function.update x i u) ∂μ

theorem axisIntegral_integrable (hg : Integrable g (axes μ m)) (i : Fin m) :
    (∀ᵐ x ∂axes μ m, Integrable (fun u => g (Function.update x i u)) μ) ∧
    Integrable (axisIntegral μ i g) (axes μ m) := by
  have hi := ((update_law μ i).integrable_comp hg.aestronglyMeasurable).mpr hg
  exact ⟨hi.prod_right_ae,hi.integral_prod_left⟩

theorem axisIntegral_congr (hgh : g =ᵐ[axes μ m] h) (i : Fin m) :
    axisIntegral μ i g =ᵐ[axes μ m] axisIntegral μ i h := by
  have he := (update_law μ i).quasiMeasurePreserving.ae_eq hgh
  exact (Measure.ae_ae_eq_curry_of_prod he).mono fun _ hx => integral_congr_ae hx

theorem axisIntegral_commute (hg : Integrable g (axes μ m)) (i j : Fin m) :
    axisIntegral μ i (axisIntegral μ j g) =ᵐ[axes μ m]
      axisIntegral μ j (axisIntegral μ i g) := by
  by_cases hij : i = j
  · subst j
    exact Filter.EventuallyEq.rfl
  have hm := ((update_law μ j).comp ((update_law μ i).prod (MeasurePreserving.id μ))).comp
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc (axes μ m) μ μ))
  have ht := (hm.integrable_comp hg.aestronglyMeasurable).mpr hg
  filter_upwards [ht.prod_right_ae] with x hx
  have hswap := integral_integral_swap
    (f := fun u v => g (Function.update (Function.update x i u) j v))
    (μ := μ) (ν := μ) hx
  simpa only [axisIntegral,Function.update_comm hij] using hswap

def integrateList (μ : Measure α) (g : Cube m α → ℝ) : List (Fin m) → Cube m α → ℝ
  | [] => g
  | i :: R => axisIntegral μ i (integrateList μ g R)

theorem integrateList_integrable (hg : Integrable g (axes μ m)) (I : List (Fin m)) :
    Integrable (integrateList μ g I) (axes μ m) := by
  induction I with
  | nil => exact hg
  | cons i _ ih => exact (axisIntegral_integrable ih i).2

theorem integrateList_perm (hg : Integrable g (axes μ m)) {I J : List (Fin m)}
    (hp : I.Perm J) : integrateList μ g I =ᵐ[axes μ m] integrateList μ g J := by
  induction hp with
  | nil => exact Filter.EventuallyEq.rfl
  | cons i _ ih => exact axisIntegral_congr ih i
  | swap i j l => exact axisIntegral_commute (integrateList_integrable hg l) _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem integrateList_affine {A : AxisLaw μ} (hg : AffineAxes A g) (I : List (Fin m)) :
    integrateList μ g I = projectList A g I := by
  have ha (R : List (Fin m)) : AffineAxes A (projectList A g R) := by
    induction R with
    | nil => exact hg
    | cons i _ ih => exact affine_midpoint ih i
  induction I with
  | nil => rfl
  | cons i R ih =>
    rw [integrateList,projectList,ih]
    exact funext (axis_average (ha R) i)

end
end Paper.ReviewMaskavg
