import Paper.RouteDualSign
import Paper.RouteDualCrossing
import Paper.RouteBondCurveHalf

/-!
# SM 1366. Opposite sides in the real plane

For a selected primal edge we project along and perpendicular to its
supporting line. In these coordinates its endpoints are real and the
drawn loop has precisely one transverse intersection with the segment.
The square-root test gives disjoint open sets partitioning the entire
complement, with the endpoints in different sets. In particular even
an unrestricted continuous plane path between them meets the curve.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve Paper.RouteCycle unitInterval
noncomputable section

variable {n : ℕ} {V : Finset Point} {C : Finset Edge} {e : Edge} {x y : Point} {q : Plane}
  {l : List Edge} {γ : Path q q} {τ : Edge → I}

def chart (e : Edge) (z : Plane) : ℂ :=
  ((if e.1.1 = e.2.1 then z.2 else z.1 : ℝ) : ℂ) +
    ((axial e z - level e : ℝ) : ℂ) * Complex.I

theorem chart_continuous (e : Edge) : Continuous (chart e) := by
  unfold chart axial
  by_cases h : e.1.1 = e.2.1 <;> simp only [h,if_true,if_false] <;> fun_prop

theorem chart_im (e : Edge) (z : Plane) :
    (chart e z).im = axial e z - level e := by simp [chart]

theorem chart_injective (e : Edge) : Function.Injective (chart e) := by
  intro z w h
  have hi := congrArg Complex.im h
  rw [chart_im,chart_im,sub_left_inj] at hi
  have hr := congrArg Complex.re h
  by_cases he : e.1.1 = e.2.1 <;> simp [chart,axial,he] at hi hr
  · exact Prod.ext hi hr
  · exact Prod.ext hr hi

theorem chart_segment (e : Edge) (x y : Point) (r : ℝ) :
    chart e (segment x y r) =
      (1-(r:ℂ))*chart e (RouteBond.vertex x) + (r:ℂ)*chart e (RouteBond.vertex y) := by
  by_cases h : e.1.1 = e.2.1 <;>
    simp only [chart,axial,RouteBond.segment,coordSegment,RouteBond.vertex,h,if_true,if_false] <;>
    push_cast <;> ring

theorem chart_mid (e : Edge) :
    chart e (mid e) =
      (chart e (RouteBond.vertex e.1) + chart e (RouteBond.vertex e.2))/2 := by
  rw [mid,chart_segment]
  push_cast
  ring

theorem chart_real (hs : side e.1 e.2) :
    (chart e (RouteBond.vertex e.1)).im = 0 ∧
      (chart e (RouteBond.vertex e.2)).im = 0 := by
  rw [chart_im,chart_im]
  by_cases h : e.1.1 = e.2.1
  · simp only [axial,RouteBond.vertex,level,if_true,h,sub_self,and_self]
  · simp only [axial,RouteBond.vertex,level,if_neg h,hs.2.resolve_left h,sub_self,and_self]

theorem chart_opposite {a b : Plane} {k : Bool} (ha : Side e k a) (hb : Side e (!k) b) :
    (chart e a).im * (chart e b).im < 0 := by
  rw [chart_im,chart_im]
  cases k
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr ha) (sub_pos.mpr hb)
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr hb)

theorem Drawn.incompatible (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : ∀ f ∈ l, f ∈ cut n V) (he : e ∈ l) :
    ¬Sides.Compatible (chart e ∘ γ) (chart e (RouteBond.vertex e.1))
      (chart e (RouteBond.vertex e.2)) := by
  obtain ⟨_,hy,_,hs,_⟩ := cut_info hv (hl e he)
  obtain ⟨ha,hb⟩ := chart_real hs
  obtain ⟨ht,ht',hm,k,δ,hδ,h₁,h₂⟩ := h.crosses e he
  refine Sides.incompatible ha hb (fun t => (chart_injective e).ne
    (h.avoids_vertices hv hl hy t)) ht ht' ?_ ?_ ?_
  · rw [Function.comp_apply,hm,chart_mid]
  · intro t r hr h'
    rw [Function.comp_apply,← chart_segment] at h'
    exact (h.crosses_once hv hl he).unique ⟨r,hr,chart_injective e h'⟩
      ⟨1/2,by norm_num,hm⟩
  · exact ⟨δ,hδ,fun u v hu hu' hv hv' => chart_opposite (h₁ u hu hu') (h₂ v hv hv')⟩

theorem Drawn.opposite_sides (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : ∀ f ∈ l, f ∈ cut n V) (he : e ∈ l) :
    ∃ U W : Set Plane, IsOpen U ∧ IsOpen W ∧ Disjoint U W ∧
      RouteBond.vertex e.1 ∈ U ∧ RouteBond.vertex e.2 ∈ W ∧
      U ∪ W = (Set.range γ)ᶜ := by
  obtain ⟨hx,hy,_⟩ := cut_info hv (hl e he)
  have hc := chart_continuous e
  have hi := chart_injective e
  obtain ⟨U,W,hu,hw,hd,ha,hb,hc'⟩ := Sides.open_partition (hc.comp γ.continuous)
    (by simp) (fun t => hi.ne (h.avoids_vertices hv hl hx t))
    (fun t => hi.ne (h.avoids_vertices hv hl hy t)) (h.incompatible hv hl he)
  refine ⟨chart e ⁻¹' U,chart e ⁻¹' W,hu.preimage hc,hw.preimage hc,
    Set.disjoint_left.mpr (fun _ hu' hw' => Set.disjoint_left.mp hd hu' hw'),ha,hb,?_⟩
  rw [← Set.preimage_union,hc',Set.preimage_compl]
  congr 1
  ext z
  simp only [Set.mem_preimage,Set.mem_range,Function.comp_apply,hi.eq_iff]

theorem Drawn.meets_every_path (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : ∀ f ∈ l, f ∈ cut n V) (he : e ∈ l)
    (η : Path (RouteBond.vertex e.1) (RouteBond.vertex e.2)) :
    ∃ u v : I, η u = γ v := by
  obtain ⟨U,W,hu,hw,hd,ha,hb,hc⟩ := h.opposite_sides hv hl he
  by_contra hn
  have hs : Set.range η ⊆ U ∪ W := by
    rw [hc]
    rintro _ ⟨u,rfl⟩ ⟨v,hv'⟩
    exact hn ⟨u,v,hv'.symm⟩
  obtain ⟨_,_,h₁,h₂⟩ := isPreconnected_range η.continuous U W hu hw hs
    ⟨_,⟨0,η.source⟩,ha⟩ ⟨_,⟨1,η.target⟩,hb⟩
  exact Set.disjoint_left.mp hd h₁ h₂

end
end Paper.RouteDual
