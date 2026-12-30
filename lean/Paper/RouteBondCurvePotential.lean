import Paper.RouteDualCurve
import Mathlib.Data.Set.Card

/-!
# Counting actual intersections along the reference grid paths

The potential of a vertex is the parity of the number of crossings with
the continuous trace along a fixed path from the origin. Contact times
are counted separately on each step. The resulting labels recover the
two sides of the cut, independently of how the trace was parametrized.
-/

set_option autoImplicit false

namespace Paper.RouteBond.Curve
open Finset unitInterval
open FinalLayer hiding Edge
open Paper.RouteDual (Edge Face Drawn cut_info)
open Paper.RouteCycle (Simple)

noncomputable section

variable {n : ℕ} {V : Finset Point} {q r : Plane} {γ : Path q r}
  {l : List Edge} {τ : Edge → I} {x y : Point} {e : Edge}

/-- All times of intersection with the indicated *closed* primal edge. -/
def contacts (γ : Path q r) (x y : Point) : Set I :=
  {t | ∃ u ∈ Set.Icc (0 : ℝ) 1, γ t = segment x y u}

/-- Crossing parity from the actual continuous trace. -/
def traceParity (γ : Path q r) (x : Point) : ℤ :=
  primitive (fun a b => ((contacts γ a b).ncard : ℤ)) x % 2

private theorem flip {t : I} (h : t ∈ contacts γ x y) : t ∈ contacts γ y x := by
  obtain ⟨u,⟨hu,hu'⟩,he⟩ := h
  exact ⟨1-u,⟨by linarith,by linarith⟩,he.trans (segment_reverse x y u).symm⟩

theorem contacts_reverse (γ : Path q r) (x y : Point) : contacts γ x y = contacts γ y x :=
  Set.Subset.antisymm (fun _ h => flip h) (fun _ h => flip h)

theorem contacts_singleton (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : l.toFinset ⊆ cut n V) (he : e ∈ l) :
    contacts γ e.1 e.2 = {τ e} := by
  have ha := h.crosses_once hv (fun _ hf => hl (List.mem_toFinset.mpr hf)) he
  have ht : τ e ∈ contacts γ e.1 e.2 := ⟨1/2,by norm_num,(h.crosses _ he).2.2.1⟩
  exact Set.ext fun t => ⟨fun hx => ha.unique hx ht,fun hx => (Set.mem_singleton_iff.mp hx).symm ▸ ht⟩

theorem contacts_empty (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : l.toFinset ⊆ cut n V) (hx : x ∈ grid n) (hy : y ∈ grid n) (ha : augmented V x y)
    (hn : (x,y) ∉ l) (hn' : (y,x) ∉ l) : contacts γ x y = ∅ := by
  refine Set.ext fun t => iff_false_intro ?_
  rintro ⟨u,hu,he⟩
  exact h.avoids_uncrossed hv (fun _ hf => hl (List.mem_toFinset.mpr hf)) hx hy ha hn hn' t hu he

theorem contact_count (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : l.toFinset ⊆ cut n V) (hx : x ∈ grid n) (hy : y ∈ grid n) (ha : augmented V x y) :
    (contacts γ x y).ncard = weight l.toFinset x y := by
  simp only [weight,List.mem_toFinset]
  by_cases h₁ : (x,y) ∈ l
  · rw [if_pos (Or.inl h₁),show contacts γ x y = _ from contacts_singleton h hv hl h₁,
      Set.ncard_singleton]
  by_cases h₂ : (y,x) ∈ l
  · rw [if_pos (Or.inr h₂),contacts_reverse,
      show contacts γ y x = _ from contacts_singleton h hv hl h₂,Set.ncard_singleton]
  rw [if_neg (not_or.mpr ⟨h₁,h₂⟩),contacts_empty h hv hl hx hy ha h₁ h₂,Set.ncard_empty]

/-- Counting actual contacts along the two axis runs gives the discrete
rectangular primitive used in the separation proof. -/
theorem traceParity_eq (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : l.toFinset ⊆ cut n V) (hx : x ∈ grid n) :
    traceParity γ x = parity l.toFinset x := by
  obtain ⟨hx,hy⟩ := grid_mem.mp hx
  unfold traceParity parity primitive
  congr 2
  · refine sum_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    have h₁ : (i,0) ∈ grid n := grid_mem.mpr ⟨by omega,by omega⟩
    have h₂ : (i+1,0) ∈ grid n := grid_mem.mpr ⟨by omega,by omega⟩
    exact congrArg Nat.cast (contact_count h hv hl h₁ h₂
      (Or.inl ⟨by simp,by simp [side,touch]; omega⟩))
  refine sum_congr rfl ?_
  intro j hj
  have hj' := mem_range.mp hj
  have h₁ : (x.1,j) ∈ grid n := grid_mem.mpr ⟨hx,by omega⟩
  have h₂ : (x.1,j+1) ∈ grid n := grid_mem.mpr ⟨hx,by omega⟩
  exact congrArg Nat.cast (contact_count h hv hl h₁ h₂
    (Or.inl ⟨by simp,by simp [side,touch]; omega⟩))

/-- The endpoints of a crossed edge have opposite crossing parities. -/
theorem opposite_sides (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : l.toFinset ⊆ cut n V) (hs : Simple (RouteDual.ends n V) l.toFinset)
    (he : (x,y) ∈ l.toFinset) : traceParity γ x ≠ traceParity γ y := by
  obtain ⟨hx,hy,_⟩ := RouteDual.cut_info hv (hl he)
  rw [traceParity_eq h hv hl hx,traceParity_eq h hv hl hy]
  exact parity_crossing hv hl (RouteDual.selected_squares hv hl (RouteDual.cycle_parity hs)) he

theorem same_side_along_walk (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : l.toFinset ⊆ cut n V) (hs : Simple (RouteDual.ends n V) l.toFinset)
    (hxy : linked (remaining V l.toFinset) (grid n) x y) :
    traceParity γ x = traceParity γ y := by
  refine linked_value hxy (traceParity γ) ?_
  intro a ha b hb he
  rw [traceParity_eq h hv hl ha,traceParity_eq h hv hl hb]
  exact parity_remaining hl (RouteDual.selected_squares hv hl (RouteDual.cycle_parity hs))
    (RouteDual.selected_triangles hv hl (RouteDual.cycle_parity hs)) ha hb he

/-- On the primal vertices the two crossing parities of a closed dual
cycle agree exactly with the two classes of the original cut. -/
theorem trace_sides (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hi : island touch V) (ho : island side (grid n \ V))
    (hl : l.toFinset ⊆ cut n V) (hs : Simple (RouteDual.ends n V) l.toFinset)
    (hx : x ∈ grid n) (hy : y ∈ grid n) :
    traceParity γ x = traceParity γ y ↔ (x ∈ V ↔ y ∈ V) := by
  have hc := RouteDual.cycle_exhausts hv hi ho hl hs
  have same {a b} (ha : a ∈ grid n) (hb : b ∈ grid n) (hm : a ∈ V ↔ b ∈ V) :
      traceParity γ a = traceParity γ b :=
    same_side_along_walk h hv hl hs (by rw [hc]; exact (two_components hv hi ho ha hb).mpr hm)
  refine ⟨?_,same hx hy⟩
  obtain ⟨⟨a,b⟩,he⟩ := cut_nonempty hv hi ho
  obtain ⟨ha,hb,_⟩ := mem_cut.mp he
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  have hn := opposite_sides h hv hl hs (x := a) (y := b) (by rw [hc]; exact he)
  intro hxy
  constructor
  · intro hx'
    by_contra hy'
    exact hn ((same (hv ha) hx (iff_of_true ha hx')).trans
      (hxy.trans (same hy hb (iff_of_false hy' hb'))))
  intro hy'
  by_contra hx'
  exact hn ((same (hv ha) hy (iff_of_true ha hy')).trans
    (hxy.symm.trans (same hx hb (iff_of_false hx' hb'))))

/-- The actual closed curve from the two component searches has a
single crossing on every cut edge. Its geometric contact counts identify
which grid vertices belong to the component containing the occupied path. -/
theorem path_side_partition {A B : Finset Point} {a b p : Point}
    (ha : a ∈ A) (hb : b ∈ A) (hs : A ⊆ grid n)
    (hab : linked touch A a b) (hp : p ∈ grid n \ A)
    (hm : markedBoundary (grid n) A B) :
    let U := piece side (grid n \ A) p
    let V := piece touch (grid n \ U) a
    ∃ (start : Face) (γ : Path (center start) (center start)) (τ : Edge → I) (l : List Edge),
      Drawn n V γ l τ ∧ l.toFinset = cut n V ∧
      (∀ x ∈ grid n, x ∈ V ↔ traceParity γ x = traceParity γ a) ∧
      (∀ x y, (x,y) ∈ cut n V → traceParity γ x ≠ traceParity γ y) := by
  intro U V
  obtain ⟨hv,hA,_,hi,ho,_⟩ := RouteDual.searches ha hs hp
  obtain ⟨_,_,start,l,s,γ,τ,hw,hne,hn,hl,hs',_,_,_,h,_⟩ :=
    RouteDual.path_boundary_curve ha hb hs hab hp hm
  have hc : Simple (RouteDual.ends n V) l.toFinset :=
    ⟨start,l,s,hw,hne,hn,rfl,hs'⟩
  have hsub : l.toFinset ⊆ cut n V := hl.le
  have ha' : a ∈ V := hA (piece_self ha)
  refine ⟨start,γ,τ,l,h,hl,?_,fun _ _ he => opposite_sides h hv hsub hc (hl.symm ▸ he)⟩
  intro x hx
  have he := trace_sides h hv hi ho hsub hc hx (hv ha')
  exact ⟨fun h' => he.mpr (iff_of_true h' ha'),fun h' => (he.mp h').mpr ha'⟩

end
end Paper.RouteBond.Curve
