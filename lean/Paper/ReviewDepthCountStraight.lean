import Paper.ReviewDepthCountExceptional

/-!
# Boundary segments far from turns

An exposed edge continues straight through a vertex unless there is a
perpendicular exposed edge there. This extends a boundary crossing to both
sides of a start which is outside the exceptional slots of all turns.
-/
set_option autoImplicit false

namespace Paper.ContourShape.Corners

open Finset Paper.DepthGeometry Paper.ContourSplit
open FinalLayer (Point)
open scoped Classical
noncomputable section

variable {ℓ k : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {W : Finset Point} {v : Vertex} {b e : Bool} {z t : ℤ}

theorem occupied_arm (ha : Arm W (ray b e z t)) :
    occupied W (line b z t) = 2 ∨ occupied W (line b z t) = 3 := by
  let q := quad W (line b z t)
  have hi : (b,e) ∈ inside q := arm_iff.mp (by simpa [rayAt] using ha)
  have aux (u : Quad) (d : D) (h : d ∈ inside u) :
      degree u = 2 ∨ degree u = 3 := by
    rcases u with ⟨p,q,r,s⟩
    revert h d
    cases p <;> cases q <;> cases r <;> cases s <;> decide +kernel
  simpa only [q,degree_eq] using aux _ _ hi

theorem hit_parallel (hc : Cross W b e z t ∨ Cross W b e z (t-1)) :
    hit W b (line b z t) := by
  simp only [hit,axis_line,axis_other]
  rcases hc with hc|hc
  · exact ⟨t,.inl rfl,wall_boundary_iff.mpr ⟨e,hc⟩⟩
  · exact ⟨t-1,.inr rfl,wall_boundary_iff.mpr ⟨e,hc⟩⟩

theorem crossing_pair (hc : Cross W b e z t ∨ Cross W b e z (t-1))
    (hn : line b z t ∉ turns W) :
    Cross W b e z t ∧ Cross W b e z (t-1) := by
  have hp : ¬hit W (!b) (line b z t) := by
    intro hh
    apply hn
    have := hit_parallel hc
    cases b <;> first | exact mem_turns.mpr ⟨hh,this⟩ | exact mem_turns.mpr ⟨this,hh⟩
  have same (i : Bool) :
      cell W (line b (inward i z) t) ↔ cell W (line b (inward i z) (t-1)) := by
    by_contra he
    apply hp
    simp only [hit,Bool.not_not,axis_line,axis_other]
    refine ⟨inward i z,by cases i <;> simp [inward],mem_boundary.mpr ?_⟩
    refine ⟨!b,t,inward i z,rfl,?_⟩
    rw [swap (!b),swap (!b),Bool.not_not]
    exact he
  simp only [Cross,same e,same (!e),or_self,and_self] at hc ⊢
  exact hc

def Ordinary (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (k : ℕ)
    (p : Vertex × Vertex) :=
  p ∈ starts V I a ∧ p ∉ nearTurns V I a k

theorem ordinary_flat_vertex (h : Slice ℓ V I a)
    (hp : Ordinary V I a k (ray b e z t)) :
    occupied (active V I a) (line b z t) = 2 ∧ line b z t ∉ turns (active V I a) := by
  have hn : line b z t ∉ turns (active V I a) :=
    fun hv => hp.2 (mem_nearTurns.mpr ⟨hp.1,_,hv,.inl rfl⟩)
  have ha : Arm (active V I a) (ray b e z t) := h.mem_starts.mp hp.1
  exact ⟨(occupied_arm ha).resolve_right (fun he => hn (is_turn (.inr he))),hn⟩

theorem ordinary_continue (h : Slice ℓ V I a)
    (hp : Ordinary V I a k (ray b e z t)) (n : ℕ) (hn : n ≤ k) :
    Cross (active V I a) b e z (t+n) ∧ Cross (active V I a) b e z (t-n-1) := by
  have hh := ordinary_flat_vertex h hp
  have ha : Arm (active V I a) (ray b e z t) := h.mem_starts.mp hp.1
  induction n with
  | zero =>
    simpa using crossing_pair (ray_arm.mp ha).2.2 hh.2
  | succ n ih =>
    obtain ⟨hr,hl⟩ := ih (by omega)
    have hr' : line b z (t+n+1) ∉ turns (active V I a) := by
      intro hv
      apply hp.2
      refine mem_nearTurns.mpr ⟨hp.1,_,hv,.inr ⟨(!b,true),?_,n,by omega,?_,hh.1⟩⟩
      · simp only [faceAt,axis_other,Bool.not_not,axis_line,inward,if_true,add_sub_cancel_right]
        exact wall_boundary_iff.mpr ⟨e,hr⟩
      · simp only [ray,pointAlong,Bool.not_not,axis_line,axis_other,if_true]
        rw [swap (!b),Bool.not_not,show t+n+1 + -((n:ℤ)+1) = t by ring]
    have hl' : line b z (t-n-1) ∉ turns (active V I a) := by
      intro hv
      apply hp.2
      refine mem_nearTurns.mpr ⟨hp.1,_,hv,.inr ⟨(!b,false),?_,n,by omega,?_,hh.1⟩⟩
      · simp only [faceAt,axis_other,Bool.not_not,axis_line,inward,Bool.false_eq_true,if_false]
        exact wall_boundary_iff.mpr ⟨e,hl⟩
      · simp only [ray,pointAlong,Bool.not_not,axis_line,axis_other,Bool.false_eq_true,if_false]
        rw [swap (!b),Bool.not_not,show t-n-1 + ((n:ℤ)+1) = t by ring]
    rw [Nat.cast_succ,← add_assoc,show t - ((n:ℤ)+1) = t-n-1 by ring]
    exact ⟨(crossing_pair (Or.inr (by simpa using hr)) hr').1,
      (crossing_pair (Or.inl hl) hl').2⟩

theorem ordinary_cross (h : Slice ℓ V I a) (hp : Ordinary V I a k (ray b e z t))
    {s : ℤ} (hs : BoxNear k t s) : Cross (active V I a) b e z s := by
  unfold BoxNear at hs
  rcases le_or_gt t s with hx|hx
  · have he := (ordinary_continue h hp (s-t).toNat (by omega)).1
    rwa [show t + ((s-t).toNat:ℤ) = s by omega] at he
  · have he := (ordinary_continue h hp (t-s-1).toNat (by omega)).2
    rwa [show t - ((t-s-1).toNat:ℤ) - 1 = s by omega] at he

end
end Paper.ContourShape.Corners
