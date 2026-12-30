import Paper.RouteDualTrace

/-!
# SM 1366. Intersections of the continuous dual trace with primal edges

The complete intersection test includes arbitrary primal vertices,
side edges and added diagonals. It identifies both curve parameters
where the two traces meet. In particular every selected edge is crossed
exactly once and every other primal edge is avoided.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve Paper.RouteCycle unitInterval
noncomputable section

variable {n : ℕ} {V : Finset Point} {e : Edge} {x y : Point} {q r : Plane}
  {l : List Edge} {γ : Path q r} {τ : Edge → I}

theorem mid_eq (h : e = (x,y) ∨ e = (y,x)) : mid e = segment x y (1/2) := by
  rcases h with rfl|rfl
  · rfl
  · have he := segment_reverse x y (1/2)
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at he
    exact he

theorem Drawn.avoids_vertices (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : ∀ e ∈ l, e ∈ cut n V) (hx : x ∈ grid n) (t : I) : γ t ≠ RouteBond.vertex x := by
  intro ht
  have hg : OnGrid n V (γ t) := .inl ⟨x,hx,ht.symm⟩
  obtain ⟨e,he,hg'⟩ := h.contacts t hg
  exact mid_avoids hv (hl _ he) x (hg'.symm.trans ht)

/-- The only meeting point of the drawn walk with the selected primal
edge is its midpoint, attained at precisely the listed crossing time. -/
theorem Drawn.segment_hit (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : ∀ e ∈ l, e ∈ cut n V) (hx : x ∈ grid n) (hy : y ∈ grid n)
    (ha : augmented V x y) (t : I) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    γ t = segment x y u ↔
      ∃ e ∈ l, t = τ e ∧ u = 1/2 ∧ (e = (x,y) ∨ e = (y,x)) := by
  constructor
  · intro ht
    have h₀ : 0 < u := hu.1.lt_of_ne fun he =>
      h.avoids_vertices hv hl hx t (ht.trans (he ▸ (segment_ends x y).1))
    have h₁ : u < 1 := hu.2.lt_of_ne fun he =>
      h.avoids_vertices hv hl hy t (ht.trans (he ▸ (segment_ends x y).2))
    have hg : OnGrid n V (γ t) := .inr ⟨x,hx,y,hy,ha,u,h₀,h₁,ht.symm⟩
    obtain ⟨e,he,hm⟩ := h.contacts t hg
    obtain ⟨_,_,hn,hs,_⟩ := cut_info hv (hl _ he)
    have haug : augmented V e.1 e.2 := .inl ⟨hn,hs⟩
    have hor : e = (x,y) ∨ e = (y,x) := by
      rcases interior_edge_unique ha haug h₀ h₁ (by norm_num : (0 : ℝ) < 1/2)
          (by norm_num : (1 : ℝ)/2 < 1) (ht.symm.trans hm) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact .inl (Prod.ext h₁ h₂)
      · exact .inr (Prod.ext h₁ h₂)
    exact ⟨e,he,h.unique e he t hm,
      segment_injective ha (ht.symm.trans (hm.trans (mid_eq hor))),hor⟩
  · rintro ⟨e,he,rfl,rfl,hor⟩
    exact (h.crosses e he).2.2.1.trans (mid_eq hor)

theorem Drawn.crosses_once (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : ∀ e ∈ l, e ∈ cut n V) (he : e ∈ l) :
    ∃! t : I, ∃ u ∈ Set.Icc (0 : ℝ) 1, γ t = segment e.1 e.2 u := by
  refine ⟨τ e,⟨1/2,by norm_num,(h.crosses e he).2.2.1⟩,?_⟩
  rintro t ⟨u,hu,ht⟩
  obtain ⟨hx,hy,hn,hs,_⟩ := cut_info hv (hl _ he)
  obtain ⟨_,_,_,rfl,_⟩ := (h.segment_hit hv hl hx hy (.inl ⟨hn,hs⟩) t hu).mp ht
  exact h.unique e he t ht

theorem Drawn.avoids_uncrossed (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : ∀ e ∈ l, e ∈ cut n V) (hx : x ∈ grid n) (hy : y ∈ grid n)
    (ha : augmented V x y) (h₁ : (x,y) ∉ l) (h₂ : (y,x) ∉ l) (t : I)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : γ t ≠ segment x y u := by
  intro ht
  obtain ⟨e,he,_,_,hor⟩ := (h.segment_hit hv hl hx hy ha t hu).mp ht
  rcases hor with rfl|rfl
  · exact h₁ he
  · exact h₂ he

/-- A primal walk from one end of a crossed edge to the other contains
a consecutive pair whose midpoint belongs to the drawn curve. -/
theorem Drawn.meets_walk (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : l.toFinset ⊆ cut n V) (hc : Simple (ends n V) l.toFinset) (he : (x,y) ∈ l)
    {w : List Point} (hi : ∀ z ∈ x :: w, z ∈ grid n)
    (hw : List.Chain' (augmented V) (x :: w)) (hy : (x :: w).getLast? = some y) :
    ∃ s a b t, x :: w = s ++ a :: b :: t ∧ ∃ u : I, γ u = segment a b (1/2) := by
  obtain ⟨s,a,b,t,hle,hab⟩ :=
    cycle_separates hv hl hc (List.mem_toFinset.mpr he) hi hw hy
  refine ⟨s,a,b,t,hle,?_⟩
  rcases hab with h'|h'
  · exact ⟨_,(h.crosses (a,b) (List.mem_toFinset.mp h')).2.2.1⟩
  · exact ⟨_,(h.crosses (b,a) (List.mem_toFinset.mp h')).2.2.1.trans (mid_eq (.inr rfl))⟩

end
end Paper.RouteDual
