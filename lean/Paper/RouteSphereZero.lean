import Paper.RouteSphereCoefficients

/-!
# S4. The zero set by coefficient induction and Fubini

The outer integral uses the first m axes. A single chosen coefficient
is nonzero almost everywhere by the induction hypothesis. Except on
its null set the last slice is a nonzero affine function on the sphere.
-/
set_option autoImplicit false

namespace Paper.RouteSphere
open MeasureTheory FinalLayer Paper.ReviewMaskavg.Surface
noncomputable section

variable {m : ℕ} {f : Cube (m+1) Sphere → ℝ}

def insertAxis (i : Fin (m+1)) (x : Cube m Sphere) (u : Sphere) : Cube (m+1) Sphere :=
  i.insertNth u x

theorem insertAxis_law (i : Fin (m+1)) :
    MeasurePreserving (fun p : Cube m Sphere × Sphere => insertAxis i p.1 p.2)
      ((axes law m).prod law) (axes law (m+1)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => law) i
  exact (MeasurePreserving.symm _ h).comp Measure.measurePreserving_swap

theorem last_law (m : ℕ) :
    MeasurePreserving (fun p : Cube m Sphere × Sphere => Fin.snoc p.1 p.2)
      ((axes law m).prod law) (axes law (m+1)) := by
  simpa only [insertAxis,Fin.insertNth_last'] using insertAxis_law (Fin.last m)

theorem zero_mass_fubini (hf : SeparatelyAffine f) :
    (axes law (m+1)).real {v | f v = 0} =
      ∫ x, law.real {u : Sphere | constantTerm f x + dot3 (linearTerm f x) u.val = 0}
        ∂axes law m := by
  let S := {v | f v = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (continuous_sphere hf).measurable
    measurable_const
  have h := last_law m
  have ht := h.measurable hS
  rw [Measure.real,← h.measure_preimage hS.nullMeasurableSet,Measure.prod_apply ht]
  have hh := integral_toReal (μ := axes law m)
    (measurable_measure_prodMk_left (ν := law) ht).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)
  rw [← hh]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change law.real {u | f (Fin.snoc x u) = 0} = _
  simp_rw [last_expansion hf]

/-- Both the choice of coefficient and its exceptional set are fixed before
testing the final axis. -/
theorem nonzero_slices_of_induction (hf : SeparatelyAffine f) (hne : f ≠ 0)
    (ih : ∀ c : Cube m Sphere → ℝ, SeparatelyAffine c → c ≠ 0 →
      axes law m {x | c x = 0} = 0) :
    ∃ c : Cube m Sphere → ℝ, (c = constantTerm f ∨ ∃ i, c = fun x => linearTerm f x i) ∧
      SeparatelyAffine c ∧ c ≠ 0 ∧
      ∀ᵐ x ∂axes law m, c x ≠ 0 ∧ (fun u => f (Fin.snoc x u)) ≠ 0 ∧
        law {u : Sphere | constantTerm f x + dot3 (linearTerm f x) u.val = 0} = 0 := by
  obtain ⟨c,hchoice,hc,hne',hx⟩ := choose_coefficient hf hne
  have ha : ∀ᵐ x ∂axes law m, c x ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using ih c hc hne'
  refine ⟨c,hchoice,hc,hne',?_⟩
  filter_upwards [ha] with x hcx
  have hs := slice_nonzero x (hx x hcx)
  refine ⟨hcx,hs,?_⟩
  have hz := one_axis_null ⟨_,_,last_expansion hf x⟩ hs
  simpa only [last_expansion hf] using hz

theorem zero_integral_of_induction (hf : SeparatelyAffine f) (hne : f ≠ 0)
    (ih : ∀ c : Cube m Sphere → ℝ, SeparatelyAffine c → c ≠ 0 →
      axes law m {x | c x = 0} = 0) :
    (∫ x, law.real {u : Sphere | constantTerm f x + dot3 (linearTerm f x) u.val = 0}
        ∂axes law m) = 0 := by
  obtain ⟨_,_,_,_,ha⟩ := nonzero_slices_of_induction hf hne ih
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [ha] with x hx using (measureReal_eq_zero_iff).mpr hx.2.2

/-- When m is zero the cube is a singleton. The first step then reduces to
the one-axis plane section, and each subsequent step uses a coefficient. -/
theorem zero_set (m : ℕ) (g : Cube m Sphere → ℝ) (hg : SeparatelyAffine g) (hne : g ≠ 0) :
    axes law m {x | g x = 0} = 0 := by
  induction m with
  | zero =>
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    have he : {y | g y = 0} = ∅ := by
      ext y
      exact iff_false_intro fun hy => hx ((congrArg g (Subsingleton.elim x y)).trans hy)
    rw [he,measure_empty]
  | succ m ih =>
    exact (measureReal_eq_zero_iff).mp
      ((zero_mass_fubini hg).trans (zero_integral_of_induction hg hne ih))

/-- The two equalities in the printed zero-set integral. -/
theorem slice_calculation (hf : SeparatelyAffine f) (hne : f ≠ 0) :
    let p := ∫ x, law.real {u : Sphere | constantTerm f x + dot3 (linearTerm f x) u.val = 0}
      ∂axes law m
    (axes law (m+1)).real {v | f v = 0} = p ∧ p = 0 :=
  ⟨zero_mass_fubini hf,zero_integral_of_induction hf hne (zero_set m)⟩

theorem nonzero_ae {g : Cube m Sphere → ℝ} (hg : SeparatelyAffine g) (hne : g ≠ 0) :
    ∀ᵐ x ∂axes law m, g x ≠ 0 := by
  rw [ae_iff]
  simpa only [ne_eq,not_not] using zero_set m g hg hne

end
end Paper.RouteSphere
