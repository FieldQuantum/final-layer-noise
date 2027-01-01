import Paper.ReviewMaskavgSurfaceAffine

/-!
# S4. A plane section has zero spherical area

The measure used here is Euclidean surface area divided by 4π. The
projection onto any nonzero vector is uniform on the diameter of the
corresponding interval. A plane lies in every strip around its level.
-/
set_option autoImplicit false

namespace Paper.RouteSphere
open MeasureTheory FinalLayer Paper.ReviewMaskavg.Surface
open scoped RealInnerProductSpace
noncomputable section

theorem strip_mass {n : Space} (hn : n ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    law.real (strip n a b) =
      max 0 (min b ‖n‖ - max a (-‖n‖)) / (2 * ‖n‖) := by
  have hr := (norm_pos_iff.mpr hn).trans_eq (radius_eq n).symm
  have hp := SphereAxis.uniformProjection_dirU2 n hr a b hab
  rw [radius_eq n] at hp
  rw [Measure.real,projected_interval]
  exact hp

theorem plane_null {n : Space} (hn : n ≠ 0) (c : ℝ) :
    law {u : Sphere | ⟪u.val,n⟫ = c} = 0 := by
  let S := {u : Sphere | ⟪u.val,n⟫ = c}
  have hn' := norm_pos_iff.mpr hn
  apply (measureReal_eq_zero_iff).mp
  refine le_antisymm ?_ measureReal_nonneg
  by_contra! h
  let ε := law.real S * ‖n‖ / 2
  have hε : 0 < ε := half_pos (mul_pos h hn')
  have hsub : S ⊆ strip n (c-ε) (c+ε) := by
    intro u hu
    change ⟪u.val,n⟫ = c at hu
    exact ⟨by linarith, by linarith⟩
  have hle := measureReal_mono (μ := law) hsub
  rw [strip_mass hn (by linarith),le_div_iff₀ (by positivity)] at hle
  have hup : max 0 (min (c+ε) ‖n‖ - max (c-ε) (-‖n‖)) ≤ 2*ε :=
    max_le (by positivity) (by linarith [min_le_left (c+ε) ‖n‖,le_max_left (c-ε) (-‖n‖)])
  have hlow : 4*ε ≤ 2*ε := by
    rw [show 4*ε = law.real S * (2*‖n‖) by unfold ε; ring]
    exact hle.trans hup
  linarith

theorem plane_area_null {n : Space} (hn : n ≠ 0) (c : ℝ) :
    area {u : Sphere | ⟪u.val,n⟫ = c} = 0 := by
  have h := plane_null hn c
  rw [law,Measure.smul_apply,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

theorem affine_section (a : ℝ) (b : Fin 3 → ℝ) :
    {u : Sphere | a + dot3 b u.val = 0} =
      {u : Sphere | ⟪u.val,(EuclideanSpace.equiv (Fin 3) ℝ).symm b⟫ = -a} := by
  ext u
  change a + dot3 b u.val = 0 ↔ dot3 b u.val = -a
  constructor <;> intro h <;> linarith

/-- A nonzero constant has no zero, while a nonzero slope cuts a plane
through the ambient Euclidean space, possibly missing the sphere. -/
theorem affine_null {a : ℝ} {b : Fin 3 → ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    law {u : Sphere | a + dot3 b u.val = 0} = 0 := by
  by_cases hb : b = 0
  · have ha := h.resolve_right (not_not.mpr hb)
    simp [hb,dot3,ha]
  rw [affine_section]
  exact plane_null (by simpa using hb) _

theorem one_axis_null {g : Sphere → ℝ} (hg : ∃ a b, ∀ u, g u = a + dot3 b u.val)
    (hne : g ≠ 0) : law {u | g u = 0} = 0 := by
  obtain ⟨a,b,h⟩ := hg
  have hc : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hz
    exact hne (funext fun u => by simp [h,hz.1,hz.2,dot3])
  simp_rw [h]
  exact affine_null hc

end
end Paper.RouteSphere
