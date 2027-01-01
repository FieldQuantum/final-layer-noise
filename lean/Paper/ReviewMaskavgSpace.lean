import Paper.ReviewMaskavgInterpolation
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# S4. A finite-dimensional space of actual measurement functions
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section

open Paper.Circuit Paper.HaarMeasure Paper.SphereAxis
variable {m : ℕ} {g h : Frame m → ℝ}

def space (m : ℕ) : Submodule ℝ C(Frame m,ℝ) where
  carrier := {f | AffineAxes concreteAxisLaw f}
  zero_mem' := by
    refine ⟨measurable_const,⟨0,by simp⟩,?_⟩
    exact fun _ _ => ⟨0,0,fun _ => by simp [dot3]⟩
  add_mem' := fun hf hg => affine_add hf hg
  smul_mem' := fun c _ hf => affine_smul hf c

abbrev Space (m : ℕ) := ↥(space m)

theorem belongs (f : Space m) : AffineAxes concreteAxisLaw f.val := f.property

def ofAffine (hg : AffineAxes concreteAxisLaw g) : Space m :=
  ⟨⟨g,affine_continuous hg⟩,hg⟩

def evaluation (m : ℕ) : Space m ≃ₗ[ℝ] (Index4 m → ℝ) where
  toFun f s := f.val (frameOf s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ofAffine (extension_affine c)
  left_inv f := Subtype.ext (ContinuousMap.ext fun x =>
    congrFun (interpolate (belongs f)).symm x)
  right_inv c := funext (extension_values c)

instance finite_space (m : ℕ) : FiniteDimensional ℝ (Space m) :=
  FiniteDimensional.of_injective (evaluation m).toLinearMap (evaluation m).injective

theorem dimension (m : ℕ) : Module.finrank ℝ (Space m) = 4^m := by
  rw [(evaluation m).finrank_eq]
  simp [Index4,Module.finrank_pi,Fintype.card_fun]

theorem norm_comparison (f : Space m) :
    normMean haarU2 f.val ≤ ‖f‖ ∧ ‖f‖ ≤ 3^m * normMean haarU2 f.val := by
  constructor
  · have hi := (affine_integrable (belongs f)).abs
    have h := integral_mono hi (integrable_const ‖f‖) (fun x => by
      change |f.val x| ≤ ‖f.val‖
      rw [← Real.norm_eq_abs]
      exact f.val.norm_coe_le_norm x)
    simpa only [integral_const,show (axes haarU2 m).real Set.univ = 1 by simp,one_smul]
      using h
  · change ‖f.val‖ ≤ _
    apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (normMean_nonnegative _ _))).mpr
    intro x
    rw [Real.norm_eq_abs]
    exact product_sup (belongs f) x

theorem continuous_normMean (m : ℕ) :
    Continuous (fun f : Space m => normMean haarU2 f.val) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun f h => ?_
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm]
  exact (normMean_sub (belongs f) (belongs h)).trans (norm_comparison (f-h)).1

theorem continuous_full (m : ℕ) :
    Continuous (fun f : Space m => full haarU2 f.val) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun f h => ?_
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm]
  exact (full_sub (belongs f) (belongs h)).trans (norm_comparison (f-h)).1

theorem continuous_single (hm : 0 < m) :
    Continuous (fun f : Space m => single concreteAxisLaw f.val) := by
  apply LipschitzWith.continuous (K := 1)
  refine LipschitzWith.of_dist_le_mul fun f h => ?_
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm]
  exact (single_sub (belongs f) (belongs h)).trans
    ((functionals (belongs (f-h)) hm).2.trans (norm_comparison (f-h)).1)

def normalized (m : ℕ) (r : ℝ) : Set (Space m) :=
  {f | normMean haarU2 f.val = 1 ∧ full haarU2 f.val ≤ r}

theorem normalized_compact (m : ℕ) (r : ℝ) : IsCompact (normalized m r) := by
  haveI : ProperSpace (Space m) := FiniteDimensional.proper ℝ (Space m)
  have hc : IsClosed (normalized m r) :=
    (isClosed_eq (continuous_normMean m) continuous_const).inter
      (isClosed_le (continuous_full m) continuous_const)
  refine (isCompact_closedBall (0 : Space m) (3^m)).of_isClosed_subset hc ?_
  intro f hf
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_comparison f).2.trans_eq (by rw [hf.1,mul_one])

def cartesian (i : Fin m) (x : Frame m) : ℝ := dirU2 (x i) 0

theorem cartesian_affine (i : Fin m) : AffineAxes concreteAxisLaw (cartesian i) := by
  have hd (v : Fin 3 → ℝ) : dot3 ![1,0,0] v = v 0 := by
    simp [dot3,Fin.sum_univ_three,vec2]
  refine ⟨(measurable_pi_apply 0).comp (measurable_dirU2.comp (measurable_pi_apply i)),
    ⟨radius ![1,0,0],?_⟩,?_⟩
  · intro x
    rw [cartesian,← hd (dirU2 (x i))]
    exact dirU2_support _ _
  · intro j x
    by_cases h : i = j
    · subst j
      exact ⟨0,![1,0,0],fun v => by simp [cartesian,hd,concreteAxisLaw]⟩
    exact ⟨cartesian i x,0,fun v => by simp [cartesian,Function.update_of_ne h,dot3]⟩

theorem cartesian_centered (i : Fin m) : full haarU2 (cartesian i) = 0 := by
  have hm (x : Frame m) : midpoint concreteAxisLaw (cartesian i) i x = 0 := by
    simp [FinalLayer.midpoint,cartesian,flipAt,concreteAxisLaw,dirU2_antipodal]
  rw [full,← midpoint_mean (cartesian_affine i) i]
  simp [hm]

theorem cartesian_nonzero (i : Fin m) : 0 < normMean haarU2 (cartesian i) := by
  apply lt_of_le_of_ne (normMean_nonnegative _ _)
  intro h
  have he := (normMean_eq_zero (cartesian_affine i)).mp h.symm
  have hh := congrFun he (fun _ => basisAt 0)
  simp [cartesian,basisAt_dir,node] at hh

theorem normalized_nonempty (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    (normalized m r).Nonempty := by
  let i : Fin m := ⟨0,hm⟩
  have h := cartesian_nonzero i
  refine ⟨ofAffine (affine_div (cartesian_affine i) (normMean haarU2 (cartesian i))),?_,?_⟩
  · exact (FinalLayer.norm_div haarU2 _ h).trans (div_self h.ne')
  · exact (full_div haarU2 (cartesian i) h).trans_le (by
      rw [cartesian_centered,zero_div]; exact hr)

end
end Paper.ReviewMaskavg
