import Paper.ContourSplitDefs
import Paper.ContourWalkArea

/-!
# Physical walls in the two frames of the counting automaton

A matching fixes one coordinate. Along the other coordinate, every
shared edge in the matching is absent from the walls. Equivalently,
in horizontal coordinates every vertical edge is in an allowed column.
Rotating through a right angle, with determinant one, puts a vertical
closing face on the horizontal axis.
-/
set_option autoImplicit false

namespace Paper.ContourWalk
open DepthGeometry (fixedAxis Aligned inc mem_gridEdges)
open ContourSplit DepthCount DepthCount.Walk DepthCount.Walk.Dir
open Finset

abbrev Dart := Vertex × Vertex

def bond (e : Dart) : Edge := s(e.1, e.2)

def X (b : Bool) (p : Vertex) : ℤ := if b then -p.2 else p.1
def Y (b : Bool) (p : Vertex) : ℤ := if b then p.1 else p.2

def column (m : Fin 4) (p : Vertex) : ℤ := if fixedAxis m then p.2 else p.1

def allowed (m : Fin 4) (p : Vertex) : Prop := column m p % 2 = (m.val % 2 : ℕ)

instance (m : Fin 4) (p : Vertex) : Decidable (allowed m p) := by
  unfold allowed
  infer_instance

def legal (m : Fin 4) (e : Dart) : Prop :=
  step e.1 e.2 ∧ (column m e.1 = column m e.2 → allowed m e.1)

theorem legal_swap {m : Fin 4} {e : Dart} (h : legal m e) : legal m e.swap := by
  obtain ⟨h₁,h₂⟩ := h
  refine ⟨?_,?_⟩
  · unfold step at h₁ ⊢
    simp only [Prod.fst_swap, Prod.snd_swap]
    omega
  · intro he
    change column m e.2 = column m e.1 at he
    unfold allowed
    rw [Prod.fst_swap,he]
    exact h₂ he.symm

theorem legal_dual {m : Fin 4} {W S : Finset FinalLayer.Point} (h : Aligned W S m)
    {p q : FinalLayer.Point} (hp : p ∈ W) (hq : q ∈ W) {b : Bool}
    (he : q = inc b p) (hd : ¬ (p ∈ S ↔ q ∈ S)) :
    ∃ e : Dart, bond e = dual (p,q) ∧ legal m e := by
  subst q
  have hneq : b = fixedAxis m → FinalLayer.coord (!b) p % 2 ≠ m.val % 2 := by
    rintro rfl ha
    exact hd (h p hp hq ha)
  cases b
  · refine ⟨((p.1+1,p.2),(p.1+1,p.2+1)), ?_,?_⟩
    · simp [dual,inc,FinalLayer.atLine,FinalLayer.coord,vertical,bond]
    · cases hf : fixedAxis m <;>
        simp [legal,step,allowed,column,hf,FinalLayer.coord] at hneq ⊢
      omega
  · refine ⟨((p.1,p.2+1),(p.1+1,p.2+1)), ?_,?_⟩
    · simp [dual,inc,FinalLayer.atLine,FinalLayer.coord,horizontal,bond]
    · cases hf : fixedAxis m <;>
        simp [legal,step,allowed,column,hf,FinalLayer.coord] at hneq ⊢
      omega

theorem legal_walls {m : Fin 4} {W S : Finset FinalLayer.Point}
    (h : Aligned W S m) {e : Dart} (he : bond e ∈ walls W S) : legal m e := by
  obtain ⟨⟨p,q⟩,hpq,hb⟩ := mem_image.mp he
  obtain ⟨hg,hd⟩ := mem_filter.mp hpq
  obtain ⟨hp,hq,b,hi⟩ := mem_gridEdges.mp hg
  obtain ⟨d,he,hl⟩ := legal_dual h hp hq hi hd
  have hh : Sym2.mk e = Sym2.mk d := hb.symm.trans he.symm
  rcases Sym2.mk_eq_mk_iff.mp hh with rfl | rfl
  · exact hl
  · exact legal_swap hl

theorem legal_catalogue {m : Fin 4} {W : Finset FinalLayer.Point} {θ : ℝ}
    {C : Finset Edge} (h : C ∈ catalogue W m θ) {e : Dart} (he : bond e ∈ C) :
    legal m e := by
  obtain ⟨_,⟨S,_,ha,hc⟩,_⟩ := mem_catalogue.mp h
  exact legal_walls ha (hc he)

/-- The step directions in the chart with axis b. -/
def dir (b : Bool) (e : Dart) : Dir :=
  if X b e.1 < X b e.2 then east else if X b e.2 < X b e.1 then west
  else if Y b e.1 < Y b e.2 then north else south

def dx : Dir → ℤ
  | east => 1
  | west => -1
  | north | south => 0

def dy : Dir → ℤ
  | north => 1
  | south => -1
  | east | west => 0

theorem step_XY (b : Bool) {p q : Vertex} (h : step p q) :
    (X b p - X b q).natAbs + (Y b p - Y b q).natAbs = 1 := by
  unfold step at h
  cases b <;> simp only [X,Y,Bool.false_eq_true,if_false,if_true] <;> omega

theorem dir_spec (b : Bool) {e : Dart} (h : step e.1 e.2) :
    dx (dir b e) = X b e.2 - X b e.1 ∧ dy (dir b e) = Y b e.2 - Y b e.1 := by
  have := step_XY b h
  unfold dir
  split_ifs <;> simp only [dx,dy] <;> omega

theorem XY_ext {b : Bool} {p q : Vertex} (hx : X b p = X b q) (hy : Y b p = Y b q) :
    p = q := by
  cases b <;> simp [X,Y] at hx hy <;> exact Prod.ext (by assumption) (by assumption)

theorem dir_inj {b : Bool} {p u v : Vertex} (hu : step p u) (hv : step p v)
    (h : dir b (p,u) = dir b (p,v)) : u = v := by
  have h₁ := dir_spec b (e := (p,u)) hu
  have h₂ := dir_spec b (e := (p,v)) hv
  rw [h] at h₁
  exact XY_ext (b := b) (sub_left_inj.mp (h₁.1.symm.trans h₂.1))
    (sub_left_inj.mp (h₁.2.symm.trans h₂.2))

theorem opposite {b : Bool} {p u v : Vertex} (hu : step u p) (hv : step p v)
    (h : dir b (u,p) = opp (dir b (p,v))) : u = v := by
  have h₁ := dir_spec b (e := (u,p)) hu
  have h₂ := dir_spec b (e := (p,v)) hv
  rw [h] at h₁
  cases hh : dir b (p,v) <;> rw [hh] at h₁ h₂ <;>
    simp only [dx,dy,opp] at h₁ h₂ <;> exact XY_ext (b := b) (by omega) (by omega)

def mode (m : Fin 4) (b : Bool) (p : Vertex) : Mode :=
  ⟨b != fixedAxis m,decide (¬ allowed m p)⟩

theorem mode_horizontal {m : Fin 4} {p : Vertex} (ha : allowed m p) :
    mode m (fixedAxis m) p = Kernel.horizontal := by
  simp [mode,ha,Kernel.horizontal]

theorem allow_diff {m : Fin 4} {p : Vertex} (ha : allowed m p) (z : Vertex) (b : Bool) :
    (column m p - column m z) % 2 = ((mode m b z).odd.toNat : ℤ) ∧
    (column m z - column m p) % 2 = ((mode m b z).odd.toNat : ℤ) := by
  by_cases hz : allowed m z <;> simp [mode,hz] <;> unfold allowed at ha hz <;> omega

theorem along (m : Fin 4) (b : Bool) (p : Vertex) :
    column m p = if b = fixedAxis m then (if b then -X b p else X b p) else Y b p := by
  cases b <;> cases hf : fixedAxis m <;> simp [column,hf,X,Y]

theorem tangential_permission {m : Fin 4} {e : Dart} (hl : legal m e)
    {b : Bool} (hy : Y b e.2 = Y b e.1) (z : Vertex) :
    (mode m b z).tangential (Y b e.1 - Y b z) = true := by
  by_cases hb : b = fixedAxis m
  · simp [mode,Mode.tangential,hb]
  have hc (p : Vertex) : column m p = Y b p := by rw [along m b,if_neg hb]
  have ha := hl.2 (by rw [hc,hc,hy])
  have hp := (allow_diff ha z b).1
  rw [hc,hc] at hp
  unfold Mode.tangential
  simp [hp]

theorem normal_permission {m : Fin 4} {e : Dart} (hl : legal m e)
    {b : Bool} (hx : X b e.2 = X b e.1) (z : Vertex) :
    ((mode m b z).rotated ||
      decide ((X b e.1 - X b z) % 2 = (mode m b z).odd.toNat)) = true := by
  by_cases hb : b = fixedAxis m
  · have hc (p : Vertex) : column m p = if b then -X b p else X b p := by
      rw [along m b,if_pos hb]
    have ha := hl.2 (by rw [hc,hc,hx])
    have hp := allow_diff ha z b
    rw [hc,hc] at hp
    have hd : (X b e.1 - X b z) % 2 = (mode m b z).odd.toNat := by
      cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hp <;> omega
    simp [hd]
  · simp [mode,hb]

theorem permission {m : Fin 4} {e : Dart} (hl : legal m e)
    {b : Bool} {z : Vertex} {w : Path} (hx : x w = X b e.1 - X b z)
    (hy : y w = Y b e.1 - Y b z) :
    available (mode m b z) w (dir b e) = true := by
  obtain ⟨h₁,h₂⟩ := dir_spec b hl.1
  unfold available
  rw [hx,hy]
  cases hd : dir b e <;> rw [hd] at h₁ h₂ <;> simp only [dx,dy] at h₁ h₂
  · exact tangential_permission hl (by omega) z
  · exact tangential_permission hl (by omega) z
  · exact normal_permission hl (by omega) z
  · exact normal_permission hl (by omega) z

theorem legal_either {m : Fin 4} {e : Dart} (h : legal m e) :
    allowed m e.1 ∨ allowed m e.2 := by
  by_cases he : column m e.1 = column m e.2
  · exact Or.inl (h.2 he)
  have hs := h.1
  unfold step at hs
  unfold allowed
  cases hf : fixedAxis m <;> simp [column,hf] at he ⊢ <;> omega

end Paper.ContourWalk
