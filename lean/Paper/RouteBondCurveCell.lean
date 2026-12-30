import Paper.RouteBondCurve

/-!
# Open-cell and triangle tests for the dual drawing

An open unit cell can meet the primal graph only along its added
diagonal. In a split cell, the open half-sized box next to either
outside corner misses that diagonal as well.
-/

set_option autoImplicit false

namespace Paper.RouteBond.Curve
open Finset unitInterval
open FinalLayer hiding Edge
open Paper.RouteDual (Edge Face cut_info base elbow divided corner outside_corners)

noncomputable section

variable {n : ℕ} {V : Finset Point} {e : Edge} {q r z : Plane} {p a x y : Point}

def Interior (p : Point) (z : Plane) :=
  (p.1 < z.1 ∧ z.1 < p.1+1) ∧ (p.2 < z.2 ∧ z.2 < p.2+1)

def Near (a : Point) (z : Plane) :=
  ((a.1:ℝ) - 1/2 < z.1 ∧ z.1 < a.1+1/2) ∧ ((a.2:ℝ) - 1/2 < z.2 ∧ z.2 < a.2+1/2)

private theorem no_integer {i j : ℕ} {s : ℝ}
    (h : (i:ℝ) < s ∧ s < (i:ℝ)+1) (he : s = j) : False := by
  rw [he] at h
  have h₁ : i < j := by exact_mod_cast h.1
  have h₂ : j < i+1 := by exact_mod_cast h.2
  omega

private theorem same_interval {i j : ℕ} {s : ℝ}
    (h : (i:ℝ) < s ∧ s < (i:ℝ)+1) (h' : (j:ℝ) < s ∧ s < (j:ℝ)+1) : i = j := by
  have h₁ : i < j+1 := by exact_mod_cast h.1.trans h'.2
  have h₂ : j < i+1 := by exact_mod_cast h'.1.trans h.2
  omega

private theorem diagonal_only (hz : Interior p z) (h : OnGrid n V z) :
    ∃ x y, diagonal V x y ∧ p = base x y ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ segment x y t = z := by
  rcases h with ⟨x,_,rfl⟩ | ⟨x,_,y,_,hxy,t,ht,ht',rfl⟩
  · exact False.elim (no_integer (j := x.1) hz.1 rfl)
  rcases hxy with ⟨_,_,h₁|h₂⟩ | hd
  · have he : (segment x y t).1 = (y.1:ℝ) := by
      change coordSegment x.1 y.1 t = _
      rw [h₁,fixed_coord]
    exact False.elim (no_integer hz.1 he)
  · have he : (segment x y t).2 = (y.2:ℝ) := by
      change coordSegment x.2 y.2 t = _
      rw [h₂,fixed_coord]
    exact False.elim (no_integer hz.2 he)
  obtain ⟨h₁,h₂,h₃⟩ := diagonal_interior hd ht ht'
  exact ⟨x,y,hd,Prod.ext (same_interval hz.1 ⟨h₁,h₂⟩)
    (same_interval hz.2 h₃),t,ht,ht',rfl⟩

private theorem before_half {i j : ℕ} (h₁ : i ≤ j+1) (h₂ : j ≤ i+1)
    (hne : i ≠ j) {t : ℝ}
    (h : (i:ℝ) - 1/2 < coordSegment i j t ∧ coordSegment i j t < (i:ℝ) + 1/2) :
    t < 1/2 := by
  unfold coordSegment at h
  rcases lt_or_gt_of_ne hne with h' | h'
  · rw [show j = i+1 by omega] at h
    push_cast at h
    linarith
  rw [show i = j+1 by omega] at h
  push_cast at h
  linarith

private theorem after_half {i j : ℕ} (h₁ : i ≤ j+1) (h₂ : j ≤ i+1)
    (hne : i ≠ j) {t : ℝ}
    (h : (j:ℝ) - 1/2 < coordSegment i j t ∧ coordSegment i j t < (j:ℝ) + 1/2) :
    1/2 < t := by
  have he : coordSegment i j t = coordSegment j i (1-t) := by
    unfold coordSegment
    ring
  rw [he] at h
  linarith only [before_half h₂ h₁ hne.symm h]

theorem square_clear (hz : Interior p z) (hd : ¬ divided V p) :
    ¬ OnGrid n V z := by
  intro h
  obtain ⟨x,y,hxy,he,_⟩ := diagonal_only hz h
  exact hd ⟨x,y,hxy,he.symm⟩

theorem corner_clear (hz : Interior p z) (ha : corner p a) (hv : a ∉ V) (hnear : Near a z) :
    ¬ OnGrid n V z := by
  intro h
  obtain ⟨x,y,hd,rfl,t,_,_,rfl⟩ := diagonal_only hz h
  have ht := hd.1
  have hn := diagonal_ne hd
  rcases (outside_corners hd ha).mp hv with rfl | rfl
  · exact not_le_of_gt (before_half ht.1 ht.2.1 hn.1 hnear.1)
      (after_half ht.2.2.1 ht.2.2.2 hn.2 hnear.2).le
  exact not_le_of_gt (before_half ht.2.2.1 ht.2.2.2 hn.2 hnear.2)
    (after_half ht.1 ht.2.1 hn.1 hnear.1).le

end
end Paper.RouteBond.Curve
