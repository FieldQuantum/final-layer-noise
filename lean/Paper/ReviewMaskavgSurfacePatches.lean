import Paper.ReviewMaskavgSurface
import Paper.BlochRateBasis

/-!
# S4. Positive mass of every open patch

The normalized spherical law has full support. A continuous test on
any finite product of spheres therefore has zero mean absolute value
only when it vanishes everywhere.
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg.Surface
open MeasureTheory FinalLayer Paper.Circuit Paper.HaarMeasure Paper.SphereAxis
open Paper.ChannelsConcrete
noncomputable section

theorem axis_surjective : Function.Surjective axis := by
  intro x
  have hn : normSq3 x.val = 1 := by
    have h := (radius_eq x.val).trans (sphere_norm x)
    change Real.sqrt (normSq3 x.val) = 1 at h
    have hs := Real.sq_sqrt (Paper.BlochRate.normSq3_nonneg x.val)
    rw [h,one_pow] at hs
    exact hs.symm
  obtain ⟨V,hV⟩ := Paper.BlochRate.exists_basis hn
  refine ⟨V,Subtype.ext ?_⟩
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  exact hV

instance : law.IsOpenPosMeasure := by
  have hc : Continuous axis := vector_continuous.subtype_mk _
  rw [← axis_law.map_eq]
  exact hc.isOpenPosMeasure_map (μ := haarU2) axis_surjective

local instance (m : ℕ) : (axes law m).IsOpenPosMeasure :=
  Measure.pi.isOpenPosMeasure (fun _ : Fin m => law)

theorem patch_positive {m : ℕ} {S : Set (Cube m Sphere)} (ho : IsOpen S) (hs : S.Nonempty) :
    0 < axes law m S :=
  ho.measure_pos _ hs

theorem continuous_definite {m : ℕ} {f : Cube m Sphere → ℝ} (hf : Continuous f) :
    (∫ x, |f x| ∂axes law m) = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hi : Integrable (fun x => |f x|) (axes law m) :=
      hf.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hz := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (f x)) hi).mp h
    exact (hf.ae_eq_iff_eq _ continuous_zero).mp (hz.mono fun _ he => abs_eq_zero.mp he)
  · rintro rfl
    simp

end
end Paper.ReviewMaskavg.Surface
