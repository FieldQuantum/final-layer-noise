import Paper.ReviewMaskavgSurfacePatches
import Paper.ReviewMaskavgCompact

/-!
# S4. Uniform improvement directly on the sphere

The only condition on the response is an affine formula in each axis.
Four-direction interpolation supplies boundedness and continuity. The
three integrals are evaluated against normalized Euclidean surface area.
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg.Surface
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.HaarMeasure Paper.SphereAxis
noncomputable section

variable {m : ℕ} {f : Cube m Sphere → ℝ}

def SeparatelyAffine (f : Cube m Sphere → ℝ) : Prop :=
  ∀ (i : Fin m) (x : Cube m Sphere), ∃ (a : ℝ) (b : Fin 3 → ℝ),
    ∀ v : Sphere, f (Function.update x i v) = a + dot3 b v.val

def directions (w : Frame m) : Cube m Sphere := axis ∘ w

theorem directions_surjective (m : ℕ) : Function.Surjective (directions (m := m)) := by
  intro x
  choose w hw using fun i => axis_surjective (x i)
  exact ⟨w,funext hw⟩

theorem directions_quotient (m : ℕ) : Topology.IsQuotientMap (directions (m := m)) := by
  have h : Continuous axis := vector_continuous.subtype_mk _
  exact IsQuotientMap.of_surjective_continuous (directions_surjective m)
    (continuous_pi fun i => h.comp (continuous_apply i))

theorem directions_update (w : Frame m) (i : Fin m) (W : Gate Qubit) :
    directions (Function.update w i W) = Function.update (directions w) i (axis W) :=
  Function.comp_update _ _ _ _

theorem expand_direction (hf : SeparatelyAffine f) (i : Fin m) (w : Frame m) :
    f (directions w) = ∑ j, coefficient (dirU2 (w i)) j *
      f (directions (Function.update w i (basisAt j))) := by
  obtain ⟨a,b,h⟩ := hf i (directions w)
  have hw := h (directions w i)
  rw [Function.update_eq_self] at hw
  change f (directions w) = a + dot3 b (dirU2 (w i)) at hw
  rw [hw,expand_slice]
  refine sum_congr rfl fun j _ => ?_
  rw [directions_update,h]
  change _ = _ * (a + dot3 b (dirU2 (basisAt j)))
  rw [basisAt_dir]

/-- Interpolate using only the algebraic slice identities. -/
theorem interpolate_sphere (hf : SeparatelyAffine f) :
    f ∘ directions = extension (fun s => f (directions (frameOf s))) := by
  let c := fun s => f (directions (frameOf s))
  have h (I : Finset (Fin m)) : ∀ w : Frame m,
      (∀ i ∉ I, ∃ k, w i = basisAt k) → f (directions w) = extension c w := by
    induction I using Finset.induction with
    | empty =>
      intro w hw
      choose s hs using fun i => hw i (by simp)
      rw [show w = frameOf s from funext hs,extension_values]
    | @insert i I hi ih =>
      intro w hw
      rw [expand_direction hf i w,interpolate_axis (extension_affine c) i w]
      refine sum_congr rfl fun k _ => congrArg (_ * ·) (ih _ ?_)
      intro j hj
      by_cases he : j = i
      · subst j
        exact ⟨k,Function.update_self _ _ _⟩
      rw [Function.update_of_ne he]
      exact hw j (by simp [he,hj])
  exact funext fun w => h univ w (by simp)

theorem pull_affine (hf : SeparatelyAffine f) : AffineAxes concreteAxisLaw (f ∘ directions) := by
  rw [interpolate_sphere hf]
  exact extension_affine _

theorem continuous_sphere (hf : SeparatelyAffine f) : Continuous f :=
  (directions_quotient m).continuous_iff.mpr (affine_continuous (pull_affine hf))

/-- The integral average at a site, including all possible values of the other axes. -/
def avg (f : Cube m Sphere → ℝ) (i : Fin m) (x : Cube m Sphere) :=
  ∫ u, f (Function.update x i u) ∂law

theorem avg_pull (hf : SeparatelyAffine f) (i : Fin m) :
    avg f i ∘ directions = midpoint concreteAxisLaw (f ∘ directions) i := by
  funext w
  rw [← axis_average (pull_affine hf)]
  simp only [Function.comp_apply,avg,directions_update]
  exact (map_mean axis_law ((continuous_sphere hf).measurable.comp (update_meas i _))).symm

theorem continuous_avg (hf : SeparatelyAffine f) (i : Fin m) : Continuous (avg f i) := by
  rw [(directions_quotient m).continuous_iff,avg_pull hf]
  exact affine_continuous (affine_midpoint (pull_affine hf) i)

theorem norm_pull (hf : Continuous f) :
    normMean haarU2 (f ∘ directions) = normMean law f :=
  map_mean (independent_axes m) hf.abs.measurable

theorem full_pull (hf : Continuous f) : full haarU2 (f ∘ directions) = full law f :=
  congrArg abs (map_mean (independent_axes m) hf.measurable)

def oneLoss (f : Cube m Sphere → ℝ) := (∑ i, normMean law (avg f i)) / (m:ℝ)

theorem single_pull (hf : SeparatelyAffine f) :
    single concreteAxisLaw (f ∘ directions) = oneLoss f := by
  unfold single oneLoss
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← avg_pull hf]
  exact norm_pull (continuous_avg hf i)

theorem equality_sphere (hf : SeparatelyAffine f) (heq : oneLoss f = normMean law f) :
    full law f = normMean law f := by
  have hc := continuous_sphere hf
  rw [← full_pull hc,← norm_pull hc]
  exact equality_case (pull_affine hf) ((single_pull hf).trans (heq.trans (norm_pull hc).symm))

/-- One rate works for every positive block size up to M and every separately
affine function, including functions with zero norm. -/
theorem uniform_sphere {M : ℕ} (hM : 0 < M) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ k, 0 < k → k ≤ M →
      ∀ g : Cube k Sphere → ℝ, SeparatelyAffine g →
        (full law g ≤ r * normMean law g → oneLoss g ≤ (1-η)*normMean law g) ∧
        oneLoss g ≤ (1-η)*normMean law g + η/r*full law g := by
  obtain ⟨η,hη,hη',hu⟩ := compact_comparison hM hr hr'
  refine ⟨η,hη,hη',?_⟩
  intro k hk hkm g hg
  have hc := continuous_sphere hg
  obtain ⟨h,_,h'⟩ := hu k hk hkm _ (pull_affine hg)
  rw [single_pull hg,norm_pull hc,full_pull hc] at h h'
  exact ⟨h,h'⟩

end
end Paper.ReviewMaskavg.Surface
