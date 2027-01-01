import Paper.RouteDualGeometry

/-!
# SM 1364. The two incident faces of each grid edge

The first coordinate indexes rows. A horizontal side has a cell above
and below it, and a vertical side has one on each side. An absent cell
is replaced by the single exterior face. Refinement of a cell to two
triangles sends each original side to the triangle with its outside
corner. An added diagonal has the two triangles as its incident faces.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteCycle
open scoped Classical
noncomputable section

/-- The adjacent square cells before the diagonal refinement. -/
def flat (n : ℕ) (e : Edge) : Option Point × Option Point :=
  let p := base e.1 e.2
  if e.1.1 = e.2.1 then
    (if 0 < p.1 then some (p.1-1,p.2) else none,
     if p.1+1 < n then some p else none)
  else
    (if 0 < p.2 then some (p.1,p.2-1) else none,
     if p.2+1 < n then some p else none)

/-- Sides on the physical frame are incident to the exterior. -/
def frame (n : ℕ) (e : Edge) : Prop :=
  (e.1.1 = e.2.1 ∧ (e.1.1 = 0 ∨ e.1.1+1 = n)) ∨
  (e.1.2 = e.2.2 ∧ (e.1.2 = 0 ∨ e.1.2+1 = n))

def refineCell (V : Finset Point) (z : Point) : Option Point → Face :=
  Option.map (fun p => (p,if divided V p then some z else none))

/-- Ordered by geometric side, independent of edge orientation. The tag
is relevant only for a divided cell, where exactly one end lies outside. -/
def ends (n : ℕ) (V : Finset Point) (e : Edge) : Face × Face :=
  let z := if e.1 ∈ V then e.2 else e.1
  (refineCell V z (flat n e).1,refineCell V z (flat n e).2)

/-- Extend the same dual construction to the added non-crossing edges. -/
def allEnds (n : ℕ) (V : Finset Point) (e : Edge) : Face × Face :=
  if side e.1 e.2 then ends n V e else
    (some (base e.1 e.2,some (elbow e.1 e.2)),some (base e.1 e.2,some (elbow e.2 e.1)))

variable {n : ℕ} {V : Finset Point} {e : Edge} {p x y : Point}

theorem flat_inc (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n) (hne : e.1 ≠ e.2)
    (hs : side e.1 e.2) (p : Point) :
    Inc (flat n) e (some p) ↔ cell n p ∧ corner p e.1 ∧ corner p e.2 := by
  simp only [grid_mem,side,touch,ne_eq,Prod.ext_iff] at hx hy hne hs
  simp only [Inc,flat,cell,base,corner]
  split_ifs <;> simp only [Option.some.injEq,reduceCtorEq,false_or,or_false,Prod.ext_iff] <;>
    omega

theorem flat_exterior (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n) (hne : e.1 ≠ e.2)
    (hs : side e.1 e.2) :
    Inc (flat n) e none ↔ frame n e := by
  simp only [grid_mem,side,touch,ne_eq,Prod.ext_iff] at hx hy hne hs
  simp only [Inc,flat,base,frame]
  split_ifs <;> simp <;> omega

theorem flat_distinct (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n) (hne : e.1 ≠ e.2)
    (hs : side e.1 e.2) :
    (flat n e).1 ≠ (flat n e).2 := by
  simp only [grid_mem,side,touch,ne_eq,Prod.ext_iff] at hx hy hne hs
  simp only [flat,base]
  split_ifs <;> simp <;> omega

theorem forget_refinement (V : Finset Point) (z : Point) (s : Option Point) :
    (refineCell V z s).map Prod.fst = s := by cases s <;> rfl

theorem forget_ends (n : ℕ) (V : Finset Point) (e : Edge) :
    ((ends n V e).1.map Prod.fst,(ends n V e).2.map Prod.fst) = flat n e := by
  simp only [ends,forget_refinement]

private theorem refine_some (z : Point) (a : Option Point) (tag : Option Point) :
    refineCell V z a = some (p,tag) ↔
      a = some p ∧ (if divided V p then some z else none) = tag := by
  cases a with
  | none => simp [refineCell]
  | some q =>
    by_cases h : q = p <;> simp [refineCell,h]

theorem ends_inc (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n) (hne : e.1 ≠ e.2)
    (hs : side e.1 e.2) (V : Finset Point) (p : Point) (tag : Option Point) :
    Inc (ends n V) e (some (p,tag)) ↔
      (cell n p ∧ corner p e.1 ∧ corner p e.2) ∧
      (if divided V p then some (if e.1 ∈ V then e.2 else e.1) else none) = tag := by
  rw [← flat_inc hx hy hne hs]
  simp only [Inc,ends,refine_some,or_and_right]

theorem ends_exterior (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n) (hne : e.1 ≠ e.2)
    (hs : side e.1 e.2) (V : Finset Point) :
    Inc (ends n V) e none ↔ frame n e := by
  rw [← flat_exterior hx hy hne hs]
  simp [Inc,ends,refineCell]

theorem ends_distinct (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n) (hne : e.1 ≠ e.2)
    (hs : side e.1 e.2) (V : Finset Point) :
    (ends n V e).1 ≠ (ends n V e).2 := by
  intro he
  apply flat_distinct hx hy hne hs
  rw [← forget_ends n V e,he]

/-- Every original side of a divided cell is a crossing. -/
theorem divided_crosses (hd : divided V p) (hx : corner p x) (hy : corner p y)
    (hne : x ≠ y) (hs : side x y) : x ∈ V ↔ y ∉ V := by
  obtain ⟨u,v,h,rfl⟩ := hd
  obtain ⟨h₁,h₂⟩ := diagonal_ne h
  have hn := hs.2
  constructor
  · intro hx' hy'
    rcases (inside_corners h hx).mp hx' with rfl|rfl <;>
      rcases (inside_corners h hy).mp hy' with rfl|rfl
    · exact hne rfl
    · exact hn.elim h₁ h₂
    · exact hn.elim h₁.symm h₂.symm
    · exact hne rfl
  · intro hy'
    by_contra hx'
    rcases (outside_corners h hx).mp hx' with rfl|rfl <;>
      rcases (outside_corners h hy).mp hy' with rfl|rfl
    · exact hne rfl
    · exact hn.elim h₁ h₂.symm
    · exact hn.elim h₁.symm h₂
    · exact hne rfl

theorem cut_info (hv : V ⊆ grid n) (he : e ∈ cut n V) :
    e.1 ∈ grid n ∧ e.2 ∈ grid n ∧ e.1 ≠ e.2 ∧ side e.1 e.2 ∧ e.1 ∈ V ∧ e.2 ∉ V := by
  obtain ⟨ha,hb,hs⟩ := mem_cut.mp he
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  exact ⟨hv ha,hb,fun h => hb' (h ▸ ha),hs,ha,hb'⟩

theorem cut_inc (hv : V ⊆ grid n) (he : e ∈ cut n V) (p : Point) (tag : Option Point) :
    Inc (ends n V) e (some (p,tag)) ↔
      (cell n p ∧ corner p e.1 ∧ corner p e.2) ∧
      (if divided V p then some e.2 else none) = tag := by
  obtain ⟨hx,hy,hn,hs,hx',_⟩ := cut_info hv he
  rw [ends_inc hx hy hn hs,if_pos hx']

theorem cut_faces (he : e ∈ cut n V) : allEnds n V e = ends n V e :=
  if_pos (mem_cut.mp he).2.2

end
end Paper.RouteDual
