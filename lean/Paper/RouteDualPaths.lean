import Paper.RouteBondCurve
import Paper.RouteDualSelected

/-!
# SM 1366. Continuous crossings along the dual walk

Joining the two halves of an edge puts its crossing at time 1/2.
Joining paths rescales the crossing times, preserving a strictly positive
interval on each side of each crossing. In particular a contact without
a change of side cannot serve as a crossing.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve Paper.RouteCycle unitInterval
noncomputable section

variable {n : ℕ} {V : Finset Point} {e : Edge} {b : Bool} {x y z : Plane}
  {s t : I}

/-- A genuine crossing with an explicit local side change. -/
def Pierces (e : Edge) (γ : Path x y) (s : I) : Prop :=
  0 < s.val ∧ s.val < 1 ∧ γ s = mid e ∧
    ∃ (b : Bool) (δ : ℝ), 0 < δ ∧
      (∀ t : I, s.val-δ < t.val → t.val < s.val → Side e b (γ t)) ∧
      (∀ t : I, s.val < t.val → t.val < s.val+δ → Side e (!b) (γ t))

def half : I := ⟨1/2,by norm_num,by norm_num⟩

def firstTime (s : I) : I :=
  ⟨s.val/2,by linarith [s.property.1],by linarith [s.property.2]⟩

def nextTime (s : I) : I :=
  ⟨(s.val+1)/2,by linarith [s.property.1],by linarith [s.property.2]⟩

theorem first_eval (γ : Path x y) (η : Path y z) (h : t.val ≤ 1/2) :
    ∃ u : I, u.val = 2*t.val ∧ (γ.trans η) t = γ u := by
  rw [Path.trans_apply,dif_pos h]
  exact ⟨_,rfl,rfl⟩

theorem next_eval (γ : Path x y) (η : Path y z) (h : 1/2 < t.val) :
    ∃ u : I, u.val = 2*t.val-1 ∧ (γ.trans η) t = η u := by
  rw [Path.trans_apply,dif_neg (not_le.mpr h)]
  exact ⟨_,rfl,rfl⟩

theorem next_reverse (γ : Path x y) (η : Path z y) (h : 1/2 < t.val) :
    ∃ u : I, u.val = 2-2*t.val ∧ (γ.trans η.symm) t = η u := by
  obtain ⟨u,hu,he⟩ := next_eval γ η.symm h
  exact ⟨unitInterval.symm u,by rw [unitInterval.coe_symm_eq,hu]; ring,he⟩

theorem first_at (γ : Path x y) (η : Path y z) (s : I) :
    (γ.trans η) (firstTime s) = γ s := by
  have h : (firstTime s).val ≤ 1/2 := by dsimp [firstTime]; linarith [s.property.2]
  obtain ⟨u,hu,he⟩ := first_eval γ η h
  rw [he,show u = s from Subtype.ext (by dsimp [firstTime] at hu; linarith)]

theorem next_at (γ : Path x y) (η : Path y z) (hs : 0 < s.val) :
    (γ.trans η) (nextTime s) = η s := by
  have h : 1/2 < (nextTime s).val := by dsimp [nextTime]; linarith
  obtain ⟨u,hu,he⟩ := next_eval γ η h
  rw [he,show u = s from Subtype.ext (by dsimp [nextTime] at hu; linarith)]

theorem half_at (γ : Path x y) (η : Path y z) : (γ.trans η) half = y := by
  obtain ⟨u,hu,he⟩ := first_eval (t := half) γ η le_rfl
  have hu' : u = 1 := by norm_num [half] at hu; exact hu
  rw [he,hu',γ.target]

theorem Pierces.first {γ : Path x y} (h : Pierces e γ s) (η : Path y z) :
    Pierces e (γ.trans η) (firstTime s) := by
  obtain ⟨hp,hs,he,b,δ,hδ,h₁,h₂⟩ := h
  have hm := lt_min hδ (sub_pos.mpr hs)
  have hu := min_le_left δ (1-s.val)
  have hv := min_le_right δ (1-s.val)
  refine ⟨by dsimp [firstTime]; linarith,by dsimp [firstTime]; linarith,
    (first_at γ η s).trans he,b,min δ (1-s.val)/2,by linarith,?_,?_⟩
  · intro t ha hb
    dsimp only [firstTime] at ha hb
    obtain ⟨u,hu',ht⟩ := first_eval (t := t) γ η (by linarith)
    rw [ht]
    exact h₁ u (by linarith) (by linarith)
  · intro t ha hb
    dsimp only [firstTime] at ha hb
    obtain ⟨u,hu',ht⟩ := first_eval (t := t) γ η (by linarith)
    rw [ht]
    exact h₂ u (by linarith) (by linarith)

theorem Pierces.next {η : Path y z} (h : Pierces e η s) (γ : Path x y) :
    Pierces e (γ.trans η) (nextTime s) := by
  obtain ⟨hp,hs,he,b,δ,hδ,h₁,h₂⟩ := h
  have hm := lt_min hδ hp
  have hu := min_le_left δ s.val
  have hv := min_le_right δ s.val
  refine ⟨by dsimp [nextTime]; linarith,by dsimp [nextTime]; linarith,
    (next_at γ η hp).trans he,b,min δ s.val/2,by linarith,?_,?_⟩
  · intro t ha hb
    dsimp only [nextTime] at ha hb
    obtain ⟨u,hu',ht⟩ := next_eval (t := t) γ η (by linarith)
    rw [ht]
    exact h₁ u (by linarith) (by linarith)
  · intro t ha hb
    dsimp only [nextTime] at ha hb
    obtain ⟨u,hu',ht⟩ := next_eval (t := t) γ η (by linarith)
    rw [ht]
    exact h₂ u (by linarith) (by linarith)

/-- One continuous dual edge crosses its own primal edge at time 1/2
and otherwise avoids the entire primal drawing. -/
structure DrawEdge (n : ℕ) (V : Finset Point) (e : Edge) (γ : Path x y) : Prop where
  crosses : Pierces e γ half
  only : ∀ t : I, OnGrid n V (γ t) → t = half

theorem join_halves {γ : Path x (mid e)} {η : Path y (mid e)}
    (h : Half n V e b γ) (h' : Half n V e (!b) η) :
    DrawEdge n V e (γ.trans η.symm) := by
  constructor
  · refine ⟨by norm_num [half],by norm_num [half],half_at γ η.symm,
      b,1/4,by norm_num,?_,?_⟩
    · intro t h₁ h₂
      dsimp only [half] at h₁ h₂
      obtain ⟨u,hu,he⟩ := first_eval (t := t) γ η.symm h₂.le
      rw [he]
      exact h.2 u (by linarith) (by linarith)
    · intro t h₁ h₂
      dsimp only [half] at h₁ h₂
      obtain ⟨u,hu,he⟩ := next_reverse (t := t) γ η h₁
      rw [he]
      exact h'.2 u (by linarith) (by linarith)
  · intro t ht
    rcases lt_trichotomy t.val (1/2) with hl|hl|hl
    · obtain ⟨u,hu,he⟩ := first_eval (t := t) γ η.symm hl.le
      rw [he] at ht
      exact (h.1 u (by linarith) ht).elim
    · exact Subtype.ext hl
    · obtain ⟨u,hu,he⟩ := next_reverse (t := t) γ η hl
      rw [he] at ht
      exact (h'.1 u (by linarith) ht).elim

theorem DrawEdge.source {γ : Path x y} (h : DrawEdge n V e γ) : ¬OnGrid n V x := by
  intro hx
  have hn := h.only 0 (by rw [γ.source]; exact hx)
  have he := congrArg Subtype.val hn
  norm_num [half] at he

theorem DrawEdge.target {γ : Path x y} (h : DrawEdge n V e γ) : ¬OnGrid n V y := by
  intro hy
  have hn := h.only 1 (by rw [γ.target]; exact hy)
  have he := congrArg Subtype.val hn
  norm_num [half] at he

/-- Either orientation of a dual step is realized by two consecutive
half paths, with the indicated change of side. -/
theorem draw_step (h : ∀ b, ∃ γ : Path (center (endAt n V e b)) (mid e), Half n V e b γ)
    {u v : Face} (hs : Step (ends n V) e u v) :
    ∃ γ : Path (center u) (center v), DrawEdge n V e γ := by
  obtain ⟨α,hα⟩ := h false
  obtain ⟨β,hβ⟩ := h true
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨α.trans β.symm,join_halves hα hβ⟩
  · exact ⟨β.trans α.symm,join_halves hβ hα⟩

end
end Paper.RouteDual
