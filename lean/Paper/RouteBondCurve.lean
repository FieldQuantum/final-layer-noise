import Paper.RouteBondDrawing
import Paper.RouteDualEnds
import Mathlib.Topology.Path

/-!
# Realizing dual edges by continuous paths

Every selected dual edge will pass through the midpoint of its own
primal edge. A first half travels from one adjacent face to the midpoint
and a second half travels into the other face. The supporting line of
the primal edge distinguishes the two approaches.
-/

set_option autoImplicit false

namespace Paper.RouteBond.Curve
open Finset unitInterval
open FinalLayer hiding Edge
open Paper.RouteDual (Edge Face cut_info)

noncomputable section

abbrev Plane := ℝ × ℝ

variable {n : ℕ} {V : Finset Point} {e f : Edge} {q r z : Plane} {p x y : Point}

def blend (s a b : ℝ) := (1-s)*a + s*b

def line (q r : Plane) : Path q r where
  toFun t := (blend t q.1 r.1, blend t q.2 r.2)
  continuous_toFun := by unfold blend; fun_prop
  source' := by simp [blend]
  target' := by simp [blend]

theorem line_apply (q r : Plane) (t : I) :
    line q r t = (blend t q.1 r.1, blend t q.2 r.2) := rfl

theorem blend_inner {s a b d k : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (ha : d < a ∧ a < k) (hb : d ≤ b ∧ b ≤ k) :
    d < blend s a b ∧ blend s a b < k := by
  unfold blend
  constructor
  · nlinarith only [mul_pos (sub_pos.mpr hs') (sub_pos.mpr ha.1),
      mul_nonneg hs (sub_nonneg.mpr hb.1)]
  · nlinarith only [mul_pos (sub_pos.mpr hs') (sub_pos.mpr ha.2),
      mul_nonneg hs (sub_nonneg.mpr hb.2)]

theorem blend_bounds {s a b d k : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : d ≤ a ∧ a ≤ k) (hb : d ≤ b ∧ b ≤ k) :
    d ≤ blend s a b ∧ blend s a b ≤ k := by
  unfold blend
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ha.1),
      mul_nonneg hs (sub_nonneg.mpr hb.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ha.2),
      mul_nonneg hs (sub_nonneg.mpr hb.2)]

/-- The actual drawn primal graph, including every vertex. -/
def OnGrid (n : ℕ) (V : Finset Point) (z : Plane) : Prop :=
  (∃ x ∈ grid n, vertex x = z) ∨
  ∃ x ∈ grid n, ∃ y ∈ grid n, augmented V x y ∧
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ segment x y t = z

def mid (e : Edge) := segment e.1 e.2 (1/2)

theorem mid_on (hv : V ⊆ grid n) (he : e ∈ cut n V) : OnGrid n V (mid e) := by
  obtain ⟨hx,hy,hn,hs,_⟩ := cut_info hv he
  exact Or.inr ⟨e.1,hx,e.2,hy,Or.inl ⟨hn,hs⟩,1/2,by norm_num,by norm_num,rfl⟩

theorem mid_injective (hv : V ⊆ grid n) (he : e ∈ cut n V) (hf : f ∈ cut n V)
    (h : mid e = mid f) : e = f := by
  obtain ⟨_,_,hn,hs,hv₁,_⟩ := cut_info hv he
  obtain ⟨_,_,hn',hs',_,hv₂⟩ := cut_info hv hf
  have he' : augmented V e.1 e.2 := Or.inl ⟨hn,hs⟩
  have hf' : augmented V f.1 f.2 := Or.inl ⟨hn',hs'⟩
  unfold mid at h
  rcases interior_edge_unique he' hf' (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    with ⟨h₁,h₂⟩ | ⟨_,h₂⟩
  · exact Prod.ext h₁.symm h₂.symm
  exact False.elim (hv₂ (h₂.symm ▸ hv₁))

theorem mid_avoids (hv : V ⊆ grid n) (he : e ∈ cut n V) (x : Point) :
    mid e ≠ vertex x := by
  obtain ⟨_,_,hn,hs,_⟩ := cut_info hv he
  exact interior_avoids_vertices (Or.inl ⟨hn,hs⟩ : augmented V e.1 e.2)
    (by norm_num) (by norm_num) x

theorem grid_bounds (hz : OnGrid n V z) :
    (0 ≤ z.1 ∧ z.1 ≤ (n:ℝ)-1) ∧ (0 ≤ z.2 ∧ z.2 ≤ (n:ℝ)-1) := by
  have aux (x : Point) (hx : x ∈ grid n) :
      (0 ≤ (x.1:ℝ) ∧ (x.1:ℝ) ≤ (n:ℝ)-1) ∧ (0 ≤ (x.2:ℝ) ∧ (x.2:ℝ) ≤ (n:ℝ)-1) := by
    obtain ⟨h₁,h₂⟩ := grid_mem.mp hx
    exact ⟨⟨Nat.cast_nonneg _,le_sub_iff_add_le.mpr (by exact_mod_cast h₁)⟩,
      ⟨Nat.cast_nonneg _,le_sub_iff_add_le.mpr (by exact_mod_cast h₂)⟩⟩
  rcases hz with ⟨x,hx,rfl⟩ | ⟨x,hx,y,hy,_,s,hs,hs',rfl⟩
  · exact aux x hx
  exact ⟨blend_bounds hs.le hs'.le (aux x hx).1 (aux y hy).1,
    blend_bounds hs.le hs'.le (aux x hx).2 (aux y hy).2⟩

/-- The dual vertices lie at square centers, at points midway from a
square center toward the tagged outside corner, or outside the frame. -/
def center : Face → Plane
  | none => (-1,-1)
  | some (p,none) => (p.1+1/2,p.2+1/2)
  | some (p,some x) => ((p.1+1/2+x.1)/2,(p.2+1/2+x.2)/2)

def axial (e : Edge) (q : Plane) := if e.1.1 = e.2.1 then q.1 else q.2

def level (e : Edge) := if e.1.1 = e.2.1 then e.1.1 else e.1.2

def Side (e : Edge) (b : Bool) (q : Plane) :=
  if b then (level e : ℝ) < axial e q else axial e q < (level e : ℝ)

def endAt (n : ℕ) (V : Finset Point) (e : Edge) (b : Bool) : Face :=
  if b then (RouteDual.ends n V e).2 else (RouteDual.ends n V e).1

/-- A half edge meets the primal graph only at its target. Its final
part stays strictly on the specified side of the supporting line. -/
def Half (n : ℕ) (V : Finset Point) (e : Edge) (b : Bool) (γ : Path q (mid e)) : Prop :=
  (∀ t : I, t.val < 1 → ¬OnGrid n V (γ t)) ∧
  (∀ t : I, 1/2 < t.val → t.val < 1 → Side e b (γ t))

end
end Paper.RouteBond.Curve
