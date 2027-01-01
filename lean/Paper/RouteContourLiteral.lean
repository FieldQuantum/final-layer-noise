import Paper.RouteContourExample
import Paper.RouteContourPhysical
import Paper.RouteContourNeighbourhood

/-!
# S11. The geometric test on a specified physical trace

Both ends lie strictly inside the same segment between consecutive
turns. Their inward steps are the two normal rays of that face. The
erasure equivalences below use the actual number of active sites in
the loop or the arc closed along this exposed face.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit ContourSplit.Winding ContourShape ContourShape.Corners
open FinalLayer (Point)
open DepthGeometry (Box Incidence active)

noncomputable section

variable {W S : Finset Point} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {ℓ k : ℕ} {b e : Bool} {z t : ℤ} {u v x : Vertex}
  {C : Finset Edge} {l : List Vertex} {θ : ℝ}

theorem normal_ray (hp : Plane W b z t k) (hn : Near k (line b z t) v)
    (hv : Arm W (v,x)) (hc : Cross W b e z (axis (!b) v)) :
    (v,x) = ray b e z (axis (!b) v) := by
  have hh := hp.arm_dir hn hv
  obtain ⟨c,d,r,s,hr⟩ := hv.ray_cases
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hr
  have he : c = b := by
    by_contra h
    have he : c = !b := by cases c <;> cases b <;> simp_all
    subst c
    exact hh.2.2 (by cases b <;> rfl)
  subst c
  simp only [axis_line,axis_other] at hh hc ⊢
  have h := hh.1
  subst r
  have he : d = e := by
    by_contra hne
    have hd : d = !e := by cases d <;> cases e <;> simp_all
    subst d
    exact hc.2 (ray_arm.mp hv).1
  subst d
  rfl

/-- The oriented segment has consecutive turns at lo and hi. Every
possible end step is forced, including the sign of its normal. -/
def Returns (W : Finset Point) (k : ℕ) (u v : Vertex) : Prop :=
  ∃ b e z t s lo hi, u = line b z t ∧ v = line b z s ∧
    lo + (k:ℤ) < t ∧ t + k < hi ∧ lo < s ∧ s < hi ∧
    line b z lo ∈ turns W ∧ line b z hi ∈ turns W ∧
    (∀ r, lo ≤ r → r < hi → Cross W b e z r) ∧
    (∀ r, lo < r → r < hi → line b z r ∉ turns W) ∧
    (∀ x, Arm W (u,x) → (u,x) = ray b e z t) ∧
    (∀ y, Arm W (v,y) → (v,y) = ray b e z s)

theorem BetweenTurns.returns (ho : BetweenTurns (active V I a) k u)
    (h : Slice ℓ V I a) (hk : k ≤ 56) (hn : Near k u v) (hv : Arm (active V I a) (v,x)) :
    Returns (active V I a) k u v := by
  obtain ⟨b,e,z,t,lo,hi,rfl,hl,hr,hl',hr',hc,ht⟩ := ho
  have hp : Plane (active V I a) b z t k := by
    refine ⟨e,fun r s h₁ h₂ => cross_section h hk (hc s ?_ ?_) h₁⟩ <;>
      unfold BoxNear at h₂ <;> omega
  have hvs := hn.coord (!b)
  rw [axis_other] at hvs
  refine ⟨b,e,z,t,axis (!b) v,lo,hi,rfl,?_,hl,hr,by omega,by omega,hl',hr',hc,ht,?_,?_⟩
  · rw [← (hp.arm_dir hn hv).1,line_axis]
  · intro y hy
    have hc' : Cross (active V I a) b e z (axis (!b) (line b z t)) := by
      rw [axis_other]
      exact hc t (by omega) (by omega)
    simpa only [axis_other] using normal_ray hp (by simp [Near]) hy hc'
  · exact fun _ hy => normal_ray hp hn hy (hc _ (by omega) (by omega))

/-- No vertex on any other exposed face can be reached in k steps.
This also excludes a short connector ending at a convex turn with
no admissible inward step. -/
theorem BetweenTurns.same_face (ho : BetweenTurns (active V I a) k u)
    (h : Slice ℓ V I a) (hk : k ≤ 56) :
    let U := active V I a
    ∃ b e z t lo hi, u = line b z t ∧ lo + (k:ℤ) < t ∧ t + k < hi ∧
      line b z lo ∈ turns U ∧ line b z hi ∈ turns U ∧
      (∀ s, lo ≤ s → s < hi → Cross U b e z s) ∧
      ∀ v, Near k u v → ∀ c, ContourShape.hit U c v →
        c = b ∧ axis b v = z ∧ lo < axis (!b) v ∧ axis (!b) v < hi ∧ v ∉ turns U := by
  obtain ⟨b,e,z,t,lo,hi,rfl,hl,hr,hl',hr',hc,ht⟩ := ho
  have hp : Plane (active V I a) b z t k := by
    refine ⟨e,fun r s h₁ h₂ => cross_section h hk (hc s ?_ ?_) h₁⟩ <;>
      unfold BoxNear at h₂ <;> omega
  refine ⟨b,e,z,t,lo,hi,rfl,hl,hr,hl',hr',hc,?_⟩
  intro v hv c hhit
  obtain ⟨r,f,hr',hf⟩ := hhit.cross
  have hx := hv.coord b
  have hy := hv.coord (!b)
  rw [axis_line] at hx
  rw [axis_other] at hy
  by_cases he : c = b
  · subst c
    have hz := hp.equal hx (by unfold BoxNear; omega) hf
    refine ⟨rfl,hz,by omega,by omega,?_⟩
    have hn := ht (axis (!b) v) (by omega) (by omega)
    rwa [← hz,line_axis] at hn
  · have he' : c = !b := by cases c <;> cases b <;> simp_all
    subst c
    rw [Bool.not_not] at hr'
    exact (hp.parallel (by unfold BoxNear; omega) hy hf).elim

theorem ordinary_segment (h : Slice ℓ V I a)
    (ha : Arc (active V I a) C l) (hk : C.card ≤ 56)
    (ho : BetweenTurns (active V I a) C.card (start l) ∨
      BetweenTurns (active V I a) C.card (finish l)) :
    let U := active V I a
    (Returns U C.card (start l) (finish l) ∨ Returns U C.card (finish l) (start l)) ∧
    RouteAreas.boundaryClose U (start l) (finish l) ∧ start l ≠ finish l := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := RouteAreas.endpoint_arms ha
  have hp := RouteAreas.endpoints (RouteAreas.trace_nonempty ha.toTrace)
  have hn := RouteAreas.trace_near ha.toTrace hp.1 hp.2
  have he := (ordinary_arc_iff ha).mpr ⟨hk,ho⟩
  refine ⟨ho.imp (fun hu => hu.returns h hk hn hy) (fun hv => hv.returns h hk hn.symm hx),
    he.boundary h,?_⟩
  intro hsame
  exact (away_iff_between.mpr (ho.elim id (fun ht => hsame.symm ▸ ht))).not_turn
    (coincident ha hsame).2

theorem removed_loop_iff (h : Slice ℓ V I a) (hl : Loop (active V I a) C l)
    (hm : C ∈ family (active V I a) S) :
    C ∈ remove (active V I a) θ S ↔ C.card ≤ 104 ∧
      ((enclosed (active V I a) l).card : ℝ) * Real.log 2 ≤ θ * C.card := by
  rw [removed_exact h (Or.inl hl),and_iff_right hm]
  simp only [Eligible,hl,show ¬Arc (active V I a) C l from loop_not_arc hl,true_and,
    false_and,or_false]

theorem removed_arc_iff (h : Slice ℓ V I a) (ha : Arc (active V I a) C l)
    (hm : C ∈ family (active V I a) S) :
    C ∈ remove (active V I a) θ S ↔ C.card ≤ 56 ∧
      (BetweenTurns (active V I a) C.card (start l) ∨
      BetweenTurns (active V I a) C.card (finish l)) ∧
      ((enclosed (active V I a) l).card : ℝ) * Real.log 2 ≤ θ * C.card := by
  rw [removed_exact h (Or.inr ha),and_iff_right hm,ordinary_arc_iff ha,and_assoc]

end
end Paper.RouteContour
