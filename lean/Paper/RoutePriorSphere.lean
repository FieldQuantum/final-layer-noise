import Paper.RoutePriorCompact
import Paper.RouteSphereDimension
import Paper.RouteSphereEquality

/-!
# S4. Transfer the sphere equality case to the sampled directions

The Cartesian response space on the product sphere and the response
space on frames both have dimension four to the number of sites. The
map given by reading the directions identifies them. This transfers the
coefficient-induction proof of rigidity to the exact physical integrals.
-/
set_option autoImplicit false
namespace Paper.RoutePrior
open Finset Real MeasureTheory FinalLayer
open Paper.SphereAxis Paper.HaarMeasure
open Paper.ReviewMaskavg Paper.ReviewMaskavg.Surface
noncomputable section

variable {m M : ℕ} {r η : ℝ}

/-- Reading all sampled directions gives a linear map on the actual
separately affine functions, without choosing a section of the sphere. -/
def readAxes (m : ℕ) : RouteSphere.affineSpace m →ₗ[ℝ] Space m where
  toFun f := ofAffine (pull_affine f.property)
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)

theorem readAxes_bijective (m : ℕ) : Function.Bijective (readAxes m) := by
  letI := RouteSphere.cartesian_finite m
  have hi : Function.Injective (readAxes m) := by
    intro f g h
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨w,rfl⟩ := directions_surjective m x
    exact congrArg (fun h : Space m => h.val w) h
  have hd : Module.finrank ℝ (RouteSphere.affineSpace m) = Module.finrank ℝ (Space m) :=
    (RouteSphere.cartesian_dimension m).trans (dimension m).symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

/-- The rigidity used to exclude equality in the compact extremum is
the sphere result based on successive resampling and null plane slices. -/
theorem frame_rigidity (hm : 0 < m) (f : Space m)
    (he : single concreteAxisLaw f.val = normMean haarU2 f.val) :
    full haarU2 f.val = normMean haarU2 f.val := by
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨g,rfl⟩ := (readAxes_bijective _).2 f
    have hg : SeparatelyAffine g.val := g.property
    have hc := continuous_sphere hg
    change single concreteAxisLaw (g.val ∘ directions) = normMean haarU2 (g.val ∘ directions) at he
    change full haarU2 (g.val ∘ directions) = normMean haarU2 (g.val ∘ directions)
    rw [single_pull hg,norm_pull hc] at he
    rw [full_pull hc,norm_pull hc]
    exact RouteSphere.equality_case hg he

/-- Obtain the gap by minimizing the single-loss deficit on the
normalized compact set for this value of m. -/
theorem sphere_gap (hm : 0 < m) (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ normalized m r, single concreteAxisLaw f.val ≤ 1-δ := by
  have hc : Continuous (fun f : Space m => 1-single concreteAxisLaw f.val) :=
    continuous_const.sub (continuous_single hm)
  obtain ⟨f,hf,hmin⟩ := (normalized_compact m r).exists_isMinOn
    (normalized_nonempty hm hr) hc.continuousOn
  have hlt : single concreteAxisLaw f.val < normMean haarU2 f.val := by
    refine lt_of_le_of_ne (functionals (belongs f) hm).2 ?_
    intro he
    exact (hf.2.trans_lt hr').ne ((frame_rigidity hm f he).trans hf.1)
  refine ⟨_,sub_pos.mpr (hlt.trans_eq hf.1),?_⟩
  intro g hg
  have ht : 1-single concreteAxisLaw f.val ≤ 1-single concreteAxisLaw g.val := hmin hg
  linarith only [ht]

/-- One contraction works for every allowed size. The normalized low
full-loss case uses the sphere gap and the other case uses the
upper bound of the single-loss functional by the original norm. -/
theorem sphere_rate (hM : 0 < M) (hr : 0 < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ CompactRate M r η := by
  choose! δ hd hgap using fun k (hk : 0 < k) => sphere_gap hk hr.le hr'
  have hn : (Icc 1 M).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,hM⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image (Icc 1 M) δ hn
  let η := min (δ j) (1/2)
  have hp : 0 < η := lt_min (hd _ (mem_Icc.mp hj).1) (by norm_num)
  refine ⟨η,hp,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro k hk hkm g hg
  have hb := (functionals hg hk).2
  rcases le_total (full haarU2 g) (r*normMean haarU2 g) with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (div_nonneg hp.le hr.le)
      (show 0 ≤ full haarU2 g from abs_nonneg _)))
    rcases (normMean_nonnegative haarU2 g).eq_or_lt with hz|hz
    · rw [← hz,mul_zero]
      exact hb.trans_eq hz.symm
    let f := ofAffine (affine_div hg (normMean haarU2 g))
    have hf : f ∈ normalized k r := by
      refine ⟨(FinalLayer.norm_div haarU2 g hz).trans (div_self hz.ne'),?_⟩
      exact (full_div haarU2 g hz).trans_le ((div_le_iff₀ hz).mpr h)
    have he : η ≤ δ k := (min_le_left _ _).trans (hmin k (mem_Icc.mpr ⟨hk,hkm⟩))
    exact (div_le_iff₀ hz).mp ((single_div concreteAxisLaw g hz).symm.trans_le
      ((hgap k hk f hf).trans (sub_le_sub_left he 1)))
  · have hh := mul_le_mul_of_nonneg_left h (div_nonneg hp.le hr.le)
    rw [← mul_assoc,div_mul_cancel₀ _ hr.ne'] at hh
    linarith only [hh,hb]

end
end Paper.RoutePrior
