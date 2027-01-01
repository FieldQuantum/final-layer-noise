import Paper.ReviewDepthCountChart
import Paper.RouteAreasPhysical

/-!
# S11. Exact distance test for a short ordinary arc

A vertex passes the test if its boundary line has no turn within the
specified number of lattice steps in either direction. The inclusive
test in the definition makes the distances to both turns strictly larger
than the length. We prove equivalence to the local half-plane description
on every short scale of an actual slice. The exceptional cover is used
only for counting.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit ContourShape ContourShape.Corners
open FinalLayer (Point)
open DepthGeometry (Box Incidence active)

noncomputable section

variable {W : Finset Point} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {ℓ k : ℕ} {b e : Bool} {z s t r : ℤ} {u v : Vertex}

/-- No turn at distance at most k on the supporting boundary line. -/
def Away (W : Finset Point) (k : ℕ) (u : Vertex) : Prop :=
  ∃ b z t, u = line b z t ∧ hit W b u ∧
    ∀ s : ℤ, (s-t).natAbs ≤ k → line b z s ∉ turns W

/-- Propagate a boundary crossing, in both directions, until a turn.
The last crossing on the negative side is indexed by its lower end. -/
theorem unbroken (hc : Cross W b e z t ∨ Cross W b e z (t-1))
    (hn : ∀ s : ℤ, (s-t).natAbs ≤ k → line b z s ∉ turns W)
    (hs : BoxNear k t s) : Cross W b e z s := by
  have h (n : ℕ) (h₀ : n ≤ k) :
      Cross W b e z (t+n) ∧ Cross W b e z (t-n-1) := by
    induction n with
    | zero => simpa using crossing_pair hc (hn t (by simp))
    | succ n ih =>
      obtain ⟨hr,hl⟩ := ih (by omega)
      rw [Nat.cast_succ,← add_assoc,show t - ((n:ℤ)+1) = t-n-1 by ring]
      exact ⟨(crossing_pair (.inr (by simpa using hr)) (hn (t+n+1) (by omega))).1,
        (crossing_pair (.inl hl) (hn (t-n-1) (by omega))).2⟩
  unfold BoxNear at hs
  rcases le_or_gt t s with hl|hr
  · have he := (h (s-t).toNat (by omega)).1
    rwa [show t + ((s-t).toNat:ℤ) = s by omega] at he
  · have he := (h (t-s-1).toNat (by omega)).2
    rwa [show t - ((t-s-1).toNat:ℤ) - 1 = s by omega] at he

/-- A perpendicular row through a boundary edge agrees with a half-line
throughout the short scale. Either it meets the face level or it crosses
a jump of the perpendicular profile. -/
theorem cross_section (h : Slice ℓ V I a) (hk : k ≤ 56)
    (hc : Cross (active V I a) b e z s) (hr : BoxNear k z r) :
    cell (active V I a) (line b r s) ↔ if e then r < z else z ≤ r := by
  rcases hc.kind with he|⟨m,hj,hm,hs⟩
  · subst z
    have hr' : BoxNear k (level V I a ⟨b,e⟩ s) (inward e (level V I a ⟨b,e⟩ s)) := by
      unfold BoxNear inward
      split <;> omega
    have hx := line_cell.mp hc.1
    have hy := (h.corner_band (near_collar hk hr' hx.1)).mp hx.2
    rw [line_cell,← h.band_face hk hr]
    exact ⟨And.left,fun hb => ⟨hb,(h.corner_band (near_collar hk hr hb)).mpr hy⟩⟩
  · subst e
    have hj' := hj.margin h
    simp only [Bool.not_not] at hj'
    have hb : band V I a b s r := band.inner (by unfold BoxNear at hr; omega)
    rw [line_cell,and_iff_right hb,h.band_strip hs]
    exact hj.side h (by unfold BoxNear at hr; omega)

theorem Away.flat (ha : Away (active V I a) k u) (h : Slice ℓ V I a)
    (hk : k ≤ 56) : Flat (active V I a) k u := by
  obtain ⟨b,z,t,rfl,hh,hn⟩ := ha
  obtain ⟨s,e,hs,hc⟩ := hh.cross
  simp only [axis_line,axis_other] at hs hc
  have hp : Cross (active V I a) b e z t ∨ Cross (active V I a) b e z (t-1) :=
    hs.elim (fun h' => Or.inl (h' ▸ hc)) (fun h' => Or.inr (h' ▸ hc))
  exact ⟨b,z,t,rfl,e,fun _ _ hr hs' => cross_section h hk (unbroken hp hn hs') hr⟩

theorem away_of_flat (hf : Flat W k u) : Away W k u := by
  obtain ⟨b,z,t,rfl,h⟩ := hf
  refine ⟨b,z,t,rfl,?_,?_⟩
  · obtain ⟨e,he⟩ := h
    have hc : Cross W b e z t := by
      unfold Cross
      rw [he _ _ (BoxNear.inward_of_close (by simp) e) (by unfold BoxNear; omega),
        he _ _ (BoxNear.inward_of_close (by simp) (!e)) (by unfold BoxNear; omega)]
      cases e <;> simp [inward]
    exact hit_parallel (Or.inl hc)
  · intro s hs ht
    obtain ⟨h₁,h₂⟩ := mem_turns.mp ht
    have hp : hit W (!b) (line b z s) := by cases b <;> assumption
    obtain ⟨r,e,hr,hc⟩ := hp.cross
    simp only [Bool.not_not,axis_line,axis_other] at hr hc
    exact h.parallel (by unfold BoxNear; omega) (by omega) hc

theorem away_iff_flat (h : Slice ℓ V I a) (hk : k ≤ 56) :
    Away (active V I a) k u ↔ Flat (active V I a) k u :=
  ⟨fun ha => ha.flat h hk,away_of_flat⟩

/-- The cover used by the counting argument may include additional
starts. Every start failing the exact distance test is in this cover. -/
theorem exceptional_start (h : Slice ℓ V I a) (hk : k ≤ 56)
    (hs : (u,v) ∈ starts V I a) (hn : ¬Away (active V I a) k u) :
    (u,v) ∈ nearTurns V I a k := by
  by_contra hb
  exact hn (away_of_flat (ordinary_flat h hk ⟨hs,hb⟩))

end
end Paper.RouteContour
