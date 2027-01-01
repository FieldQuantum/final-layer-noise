import Paper.RouteDualSeparation

/-!
# SM 1366. The closed curve disconnects the primal graph

Each surviving edge traces a connected segment in the complement.
Hence membership in either open side of the curve propagates along
all remaining primal edges. A crossed edge witnesses failure of
connectivity after precisely the selected edges are removed.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve Paper.RouteCycle unitInterval
noncomputable section

variable {n : ℕ} {V : Finset Point} {C : Finset Edge} {e : Edge} {q : Plane}
  {l : List Edge} {γ : Path q q} {τ : Edge → I}

/-- A connected path in disjoint open sets stays in the set in
which it starts. -/
private theorem same_side {U W : Set Plane} (hu : IsOpen U) (hw : IsOpen W)
    (hd : Disjoint U W) {a b : Plane} (η : Path a b) (hs : Set.range η ⊆ U ∪ W) :
    a ∈ U ↔ b ∈ U := by
  have aux (z w : Plane) (hz : z ∈ Set.range η) (hw' : w ∈ Set.range η)
      (h : z ∈ U) : w ∈ U := by
    by_contra hn
    obtain ⟨_,_,h₁,h₂⟩ := isPreconnected_range η.continuous U W hu hw hs
      ⟨z,hz,h⟩ ⟨w,hw',(hs hw').resolve_left hn⟩
    exact Set.disjoint_left.mp hd h₁ h₂
  exact ⟨aux a b ⟨0,η.source⟩ ⟨1,η.target⟩,aux b a ⟨1,η.target⟩ ⟨0,η.source⟩⟩

theorem Drawn.constant_on_remaining (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : ∀ f ∈ l, f ∈ cut n V) {U W : Set Plane} (hu : IsOpen U) (hw : IsOpen W)
    (hd : Disjoint U W) (hc : U ∪ W = (Set.range γ)ᶜ) :
    ConstantOnEdges (remaining V l.toFinset) (grid n) (fun x => RouteBond.vertex x ∈ U) := by
  intro x hx y hy he
  have hn : ¬ ((x,y) ∈ l ∨ (y,x) ∈ l) := by
    intro h'
    simpa [weight,List.mem_toFinset,h'] using he.2
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  apply same_side hu hw hd (line (RouteBond.vertex x) (RouteBond.vertex y))
  rw [hc]
  rintro _ ⟨u,rfl⟩ ⟨t,ht⟩
  exact h.avoids_uncrossed hv hl hx hy he.1 h₁ h₂ t u.property ht

theorem Drawn.separates_graph (h : Drawn n V γ l τ) (hv : V ⊆ grid n)
    (hl : ∀ f ∈ l, f ∈ cut n V) (he : e ∈ l) :
    ¬linked (remaining V l.toFinset) (grid n) e.1 e.2 := by
  obtain ⟨U,W,hu,hw,hd,ha,hb,hc⟩ := h.opposite_sides hv hl he
  intro hxy
  have h' := hxy _ (h.constant_on_remaining hv hl hu hw hd hc)
  exact Set.disjoint_left.mp hd (h'.mp ha) hb

theorem curve_disconnects (hv : V ⊆ grid n) (hC : C ⊆ cut n V)
    (h : Simple (ends n V) C) : ¬island (remaining V C) (grid n) := by
  obtain ⟨start,l,s,hw,hne,hn,rfl,_⟩ := h
  have hm : ∀ e ∈ l, e ∈ cut n V := fun _ he => hC (List.mem_toFinset.mpr he)
  obtain ⟨γ,τ,hγ⟩ := draw_closed hw hv (fun _ he => half_edge hv he) hne hn hm
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil l hne
  obtain ⟨hx,hy,_⟩ := cut_info hv (hm _ he)
  exact fun hi => hγ.separates_graph hv hm he (hi.2 _ hx _ hy)

end
end Paper.RouteDual
