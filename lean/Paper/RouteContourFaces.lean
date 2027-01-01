import Paper.RouteContourShort
import Mathlib.Data.Nat.Find

/-!
# S11. The two turns delimiting a straight boundary segment

Extend the oriented exposed edge in both directions until the first
failure. The extreme vertices are turns and every intermediate vertex
is flat. This identifies the literal strict-distance test with the
finite local condition used in the contour erasure proof.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit ContourShape ContourShape.Corners
open FinalLayer (Point)
open DepthGeometry (Box Incidence active)
open scoped Classical

noncomputable section

variable {W : Finset Point} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {ℓ k : ℕ} {b e : Bool} {z s t r : ℤ} {u : Vertex}
  {C : Finset Edge} {l : List Vertex}

/-- Two adjacent exposed edges facing the same way cannot have a turn
between them. -/
theorem no_turn (hc : Cross W b e z t) (hp : Cross W b e z (t-1)) :
    line b z t ∉ turns W := by
  have hm : Plane W b z t 0 := by
    refine ⟨e,?_⟩
    intro r s hr hs
    have ht : Cross W b e z s := by
      have he : s = t ∨ s = t-1 := by unfold BoxNear at hs; omega
      rcases he with rfl|rfl <;> assumption
    have hu : r = z ∨ r = z-1 := by unfold BoxNear at hr; omega
    rcases hu with rfl|rfl <;> cases e <;>
      simp only [Cross,inward,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ↓reduceIte] at ht ⊢ <;> first | exact iff_of_true ht.1 (by omega)
                                      | exact iff_of_false ht.2 (by omega)
  intro hv
  obtain ⟨h₁,h₂⟩ := mem_turns.mp hv
  exact hm.no_hit (by cases b <;> assumption)

theorem cross_bounds (hc : Cross W b e z s) :
    0 ≤ s ∧ s ≤ ((∑ p ∈ W, (p.1+p.2) : ℕ) : ℤ) := by
  have hsum (p : Point) (hp : p ∈ W) : p.1 + p.2 ≤ ∑ q ∈ W, (q.1 + q.2) :=
    single_le_sum (f := fun q : Point => q.1+q.2) (fun _ _ => Nat.zero_le _) hp
  have hx := hc.1
  cases b <;> simp only [cell,line,Bool.false_eq_true,↓reduceIte] at hx <;>
    have := hsum _ hx.2.2 <;> omega

/-- Both ends are actual turns of the exposed segment. Coordinates along
the face are measured in the original unit lattice. -/
def BetweenTurns (W : Finset Point) (k : ℕ) (u : Vertex) : Prop :=
  ∃ b e z t lo hi, u = line b z t ∧ lo + (k:ℤ) < t ∧ t + k < hi ∧
    line b z lo ∈ turns W ∧ line b z hi ∈ turns W ∧
    (∀ s, lo ≤ s → s < hi → Cross W b e z s) ∧
    (∀ s, lo < s → s < hi → line b z s ∉ turns W)

theorem Away.between (h : Away W k u) : BetweenTurns W k u := by
  obtain ⟨b,z,t,rfl,hh,hn⟩ := h
  obtain ⟨r,e,hr,hc⟩ := hh.cross
  simp only [axis_line,axis_other] at hr hc
  have hp : Cross W b e z t ∨ Cross W b e z (t-1) :=
    hr.elim (fun h' => Or.inl (h' ▸ hc)) (fun h' => Or.inr (h' ▸ hc))
  have neg : ∃ n : ℕ, ¬Cross W b e z (t-n-1) := by
    refine ⟨t.toNat,fun he => ?_⟩
    have := (cross_bounds he).1
    omega
  have pos : ∃ n : ℕ, ¬Cross W b e z (t+n) := by
    refine ⟨(((∑ p ∈ W, (p.1+p.2) : ℕ) : ℤ) - t + 1).toNat,fun he => ?_⟩
    have := (cross_bounds he).2
    omega
  let L := Nat.find neg
  let R := Nat.find pos
  have he₁ : ¬Cross W b e z (t-L-1) := Nat.find_spec neg
  have he₂ : ¬Cross W b e z (t+R) := Nat.find_spec pos
  have hl : k < L := by
    apply lt_of_not_ge
    intro hle
    have hb : BoxNear k t (t-L-1) := by unfold BoxNear; omega
    exact he₁ (unbroken hp hn hb)
  have hr : k < R := by
    apply lt_of_not_ge
    intro hle
    have hb : BoxNear k t (t+R) := by unfold BoxNear; omega
    exact he₂ (unbroken hp hn hb)
  have hs (s : ℤ) (hl : t-L ≤ s) (hr : s < t+R) : Cross W b e z s := by
    rcases le_or_gt t s with hle|hgt
    · have hm : (s-t).toNat < Nat.find pos := by change _ < R; omega
      have he := not_not.mp (Nat.find_min pos hm)
      rwa [show t + ((s-t).toNat:ℤ) = s by omega] at he
    · have hm : (t-s-1).toNat < Nat.find neg := by change _ < L; omega
      have he := not_not.mp (Nat.find_min neg hm)
      rwa [show t - ((t-s-1).toNat:ℤ) - 1 = s by omega] at he
  refine ⟨b,e,z,t,t-L,t+R,rfl,by omega,by omega,?_,?_,hs,?_⟩
  · apply Classical.byContradiction
    intro hturn
    have h₀ := hs (t-L) le_rfl (by omega)
    exact he₁ (crossing_pair (Or.inl h₀) hturn).2
  · apply Classical.byContradiction
    intro hturn
    have h₀ := hs (t+R-1) (by omega) (by omega)
    exact he₂ (crossing_pair (Or.inr h₀) hturn).1
  · intro s h₁ h₂
    exact no_turn (hs s h₁.le h₂) (hs _ (by omega) (by omega))

theorem away_iff_between :
    Away W k u ↔ BetweenTurns W k u := by
  refine ⟨Away.between,?_⟩
  rintro ⟨b,e,z,t,lo,hi,rfl,hlo,hhi,_,_,hc,hn⟩
  exact ⟨b,z,t,rfl,hit_parallel (Or.inl (hc t (by omega) (by omega))),
    fun s hs => hn s (by omega) (by omega)⟩

theorem ordinary_arc_iff (ha : Arc W C l) :
    Eligible W C l ↔ C.card ≤ 56 ∧
      (BetweenTurns W C.card (start l) ∨ BetweenTurns W C.card (finish l)) := by
  simp only [Eligible,show ¬Loop W C l from fun hl => loop_not_arc hl ha,ha,false_and,
    false_or,true_and,away_iff_between]

end
end Paper.RouteContour
