import Paper.ContourShapeProfile
import Paper.ContourSplitGrid

/-!
# Boundary starts in a planar neighbourhood

Within distance `k` of a flat point, the four cells at *every* vertex agree
with an integer half-plane. A boundary start there is normal to that same
line and the intervening segment has no shared edges. No planarity theorem
for arbitrary walks is needed.
-/

set_option autoImplicit false

namespace Paper.ContourShape
open Paper.ContourSplit
open FinalLayer (Point)
noncomputable section

def inward (e : Bool) (z : ℤ) := if e then z-1 else z

def move (e : Bool) (z : ℤ) := if e then z-1 else z+1

def ray (b e : Bool) (z t : ℤ) : Vertex × Vertex := (line b z t,line b (move e z) t)

def Arm (W : Finset Point) (p : Vertex × Vertex) : Prop :=
  ¬interior W p.1 ∧ s(p.1,p.2) ∈ internal W

def Cross (W : Finset Point) (b e : Bool) (z t : ℤ) : Prop :=
  cell W (line b (inward e z) t) ∧ ¬cell W (line b (inward (!e) z) t)

variable {W : Finset Point} {b e : Bool} {z t r s : ℤ} {u x v y : Vertex} {k : ℕ}

theorem Arm.ray_cases (h : Arm W (u,x)) :
    ∃ b e z t, (u,x) = ray b e z t := by
  obtain ⟨i,j,h' | h'⟩ := internal_cases h.2
  · change s(u,x) = s((i,j),(i+1,j)) at h'
    rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨true,false,i,j,rfl⟩
    · exact ⟨true,true,i+1,j,by simp [ray,move,line]⟩
  · change s(u,x) = s((i,j),(i,j+1)) at h'
    rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨false,false,j,i,rfl⟩
    · exact ⟨false,true,j+1,i,by simp [ray,move,line]⟩

theorem ray_shared :
    s((ray b e z t).1,(ray b e z t).2) ∈ internal W ↔
    cell W (line b (inward e z) t) ∧ cell W (line b (inward e z) (t-1)) := by
  cases b <;> cases e
  · exact mem_vertical
  · rw [Sym2.eq_swap]
    simpa only [ray,line,move,inward,vertical,↓reduceIte,Bool.false_eq_true,sub_add_cancel]
      using (mem_vertical (x:=t) (y:=z-1) (W:=W))
  · exact mem_horizontal
  · rw [Sym2.eq_swap]
    simpa only [ray,line,move,inward,horizontal,↓reduceIte,sub_add_cancel]
      using (mem_horizontal (x:=z-1) (y:=t) (W:=W))

theorem ray_arm :
    Arm W (ray b e z t) ↔
    cell W (line b (inward e z) t) ∧ cell W (line b (inward e z) (t-1)) ∧
      (Cross W b e z t ∨ Cross W b e z (t-1)) := by
  unfold Arm
  rw [ray_shared]
  cases b <;> cases e <;>
    simp only [ray,ContourSplit.interior,line,inward,Cross,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte] <;> tauto

def BoxNear (k : ℕ) (z r : ℤ) : Prop := z - k - 1 ≤ r ∧ r ≤ z + k

def Plane (W : Finset Point) (b : Bool) (z t : ℤ) (k : ℕ) : Prop :=
  ∃ e : Bool, ∀ r s, BoxNear k z r → BoxNear k t s →
    (cell W (line b r s) ↔ if e then r < z else z ≤ r)

theorem BoxNear.inward_of_close (h : (z-r).natAbs ≤ k) (e : Bool) :
    BoxNear k z (inward e r) := by
  unfold BoxNear inward
  split <;> omega

theorem Plane.equal (h : Plane W b z t k) (hr : (z-r).natAbs ≤ k)
    (hs : BoxNear k t s) (hc : Cross W b e r s) : r = z := by
  obtain ⟨d,hd⟩ := h
  have h₁ := (hd _ _ (BoxNear.inward_of_close hr e) hs).mp hc.1
  have h₂ := mt (hd _ _ (BoxNear.inward_of_close hr (!e)) hs).mpr hc.2
  cases d <;> cases e <;>
    simp only [inward,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h₁ h₂ <;>
    omega

theorem Plane.parallel (h : Plane W b z t k) (hr : BoxNear k z r)
    (hs : (t-s).natAbs ≤ k) : ¬ Cross W (!b) e s r := by
  obtain ⟨d,hd⟩ := h
  rintro ⟨h₁,h₂⟩
  rw [swap, Bool.not_not] at h₁ h₂
  exact h₂ ((hd _ _ hr (BoxNear.inward_of_close hs (!e))).mpr
    ((hd _ _ hr (BoxNear.inward_of_close hs e)).mp h₁))

def Near (k : ℕ) (u v : Vertex) : Prop :=
  (u.1-v.1).natAbs ≤ k ∧ (u.2-v.2).natAbs ≤ k

theorem Near.coord (h : Near k u v) (b : Bool) :
    (axis b u-axis b v).natAbs ≤ k := by
  cases b
  · exact h.2
  · exact h.1

theorem Plane.arm_dir (h : Plane W b z t k) (hn : Near k (line b z t) v)
    (ha : Arm W (v,y)) :
    axis b v = z ∧ axis (!b) y = axis (!b) v ∧ axis b y ≠ axis b v := by
  obtain ⟨c,e,r,s,he⟩ := ha.ray_cases
  rw [he,ray_arm] at ha
  obtain ⟨_,_,hc⟩ := ha
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hr := hn.coord b
  have hs := hn.coord (!b)
  by_cases hh : c = b
  · subst c
    change (axis b (line b z t) - axis b (line b r s)).natAbs ≤ k at hr
    change (axis (!b) (line b z t) - axis (!b) (line b r s)).natAbs ≤ k at hs
    simp only [axis_line,axis_other] at hr hs
    have h₁ : r = z := by
      rcases hc with h' | h' <;> exact h.equal hr (by unfold BoxNear; omega) h'
    simp only [ray,axis_line,axis_other,h₁,true_and,move]
    split <;> omega
  · have he : c = !b := by cases c <;> cases b <;> simp_all
    subst c
    change (axis b (line b z t) - axis b (line (!b) r s)).natAbs ≤ k at hr
    change (axis (!b) (line b z t) - axis (!b) (line (!b) r s)).natAbs ≤ k at hs
    rw [axis_line,show axis b (line (!b) r s) = s by cases b <;> rfl] at hr
    rw [axis_other,axis_line] at hs
    exfalso
    rcases hc with h' | h' <;> exact h.parallel (by unfold BoxNear; omega) hs h'

open scoped Classical in
def normal (W : Finset Point) (u : Vertex) : Bool :=
  decide (∃ x, Arm W (u,x) ∧ x.1 ≠ u.1)

theorem Plane.normal_eq (h : Plane W b z t k) (hn : Near k (line b z t) v)
    (ha : Arm W (v,y)) : normal W v = b := by
  classical
  have hh := h.arm_dir hn ha
  cases b
  · have he : ¬ ∃ x, Arm W (v,x) ∧ x.1 ≠ v.1 := by
      rintro ⟨x,hx,hne⟩
      exact hne (h.arm_dir hn hx).2.1
    simp only [normal,decide_eq_false he]
  · have he : ∃ x, Arm W (v,x) ∧ x.1 ≠ v.1 := ⟨y,ha,hh.2.2⟩
    simp only [normal,decide_eq_true he]

theorem Plane.boundary (h : Plane W b z t k) (hs : BoxNear k t s) :
    ¬(cell W (line b z s) ∧ cell W (line b (z-1) s)) := by
  obtain ⟨e,he⟩ := h
  rintro ⟨h₁,h₂⟩
  have h₃ := (he z s (by unfold BoxNear; omega) hs).mp h₁
  have h₄ := (he (z-1) s (by unfold BoxNear; omega) hs).mp h₂
  cases e <;> simp only [Bool.false_eq_true,↓reduceIte] at h₃ h₄ <;> omega

theorem Plane.straight (h : Plane W b z t k) (hn : Near k (line b z t) v)
    (ha : Arm W (v,y)) : ContourSplit.straight W (line b z t) v := by
  have hh := (h.arm_dir hn ha).1
  cases b
  · refine Or.inl ⟨hh.symm,?_⟩
    intro s hs hs'
    rw [mem_horizontal]
    have ht : (t-v.1).natAbs ≤ k := hn.1
    change min t v.1 ≤ s at hs
    change s < max t v.1 at hs'
    exact h.boundary (s:=s) (by unfold BoxNear; omega)
  · refine Or.inr ⟨hh.symm,?_⟩
    intro s hs hs'
    rw [mem_vertical]
    have ht : (t-v.2).natAbs ≤ k := hn.2
    change min t v.2 ≤ s at hs
    change s < max t v.2 at hs'
    exact h.boundary (s:=s) (by unfold BoxNear; omega)

def Flat (W : Finset Point) (k : ℕ) (u : Vertex) : Prop :=
  ∃ b z t, u = line b z t ∧ Plane W b z t k

def Agree (W : Finset Point) (u x v y : Vertex) : Prop :=
  normal W u = normal W v ∧
    ((normal W u = false ∧ u.2 = v.2 ∧ x.1 = u.1 ∧ y.1 = v.1) ∨
     (normal W u = true ∧ u.1 = v.1 ∧ x.2 = u.2 ∧ y.2 = v.2)) ∧
    straight W u v

theorem Flat.agree (h : Flat W k u) (hn : Near k u v)
    (hu : Arm W (u,x)) (hv : Arm W (v,y)) : Agree W u x v y := by
  obtain ⟨b,z,t,rfl,h⟩ := h
  have h₀ : Near k (line b z t) (line b z t) := by simp [Near]
  have h₁ := h.arm_dir h₀ hu
  have h₂ := h.arm_dir hn hv
  have h₃ := h.normal_eq h₀ hu
  have h₄ := h.normal_eq hn hv
  refine ⟨h₃.trans h₄.symm,?_,h.straight hn hv⟩
  cases b
  · exact Or.inl ⟨h₃,h₂.1.symm,h₁.2.1,h₂.2.1⟩
  · exact Or.inr ⟨h₃,h₂.1.symm,h₁.2.1,h₂.2.1⟩

theorem Near.symm (h : Near k u v) : Near k v u := by unfold Near at *; omega

theorem Agree.symm (h : Agree W u x v y) : Agree W v y u x := by
  refine ⟨h.1.symm,?_,?_⟩
  · rcases h.2.1 with ⟨he,hn,hx,hy⟩ | ⟨he,hn,hx,hy⟩
    · exact Or.inl ⟨h.1.symm.trans he,hn.symm,hy,hx⟩
    · exact Or.inr ⟨h.1.symm.trans he,hn.symm,hy,hx⟩
  · rcases h.2.2 with ⟨he,h₁⟩ | ⟨he,h₁⟩
    · exact Or.inl ⟨he.symm,by rw [min_comm,max_comm,←he]; exact h₁⟩
    · exact Or.inr ⟨he.symm,by rw [min_comm,max_comm,←he]; exact h₁⟩

end
end Paper.ContourShape
