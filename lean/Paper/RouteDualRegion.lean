import Paper.RouteBondCurveCell

/-!
# SM 1364. The open regions of the actual augmented drawing

Inside a unit square, use the sum of distances from the two coordinate
lines through a corner. For a divided square this sum equals one on the
diagonal and is less than one on the open triangle next to that corner.
The two outside corners give complementary tests.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve
noncomputable section

variable {n : ℕ} {V : Finset Point} {p q x y : Point} {z : Plane} {i j : ℕ} {u t : ℝ}

def offset (i j : ℕ) (t : ℝ) : ℝ := if j = i then t-i else i+1-t

def radius (p a : Point) (z : Plane) : ℝ := offset p.1 a.1 z.1 + offset p.2 a.2 z.2

/-- Open subsets of the real plane for the designated face labels.
The exterior includes the entire complement of the closed frame. -/
def region (n : ℕ) : Face → Set Plane
  | none => {z | z.1 < 0 ∨ z.2 < 0 ∨ (n:ℝ)-1 < z.1 ∨ (n:ℝ)-1 < z.2}
  | some (p,none) => {z | Interior p z}
  | some (p,some a) => {z | Interior p z ∧ radius p a z < 1}

theorem interior_unique (hp : Interior p z) (hq : Interior q z) : p = q := by
  have h (i j : ℕ) (s : ℝ) (hi : i < s ∧ s < i+1) (hj : j < s ∧ s < j+1) : i = j := by
    have h₁ : i < j+1 := by exact_mod_cast hi.1.trans hj.2
    have h₂ : j < i+1 := by exact_mod_cast hj.1.trans hi.2
    omega
  exact Prod.ext (h _ _ _ hp.1 hq.1) (h _ _ _ hp.2 hq.2)

theorem offset_open (j : ℕ) (hu : (i:ℝ) < u ∧ u < i+1) :
    0 < offset i j u ∧ offset i j u < 1 := by
  unfold offset
  split <;> constructor <;> linarith

private theorem offset_pair (hn : i ≠ j) (t : ℝ) :
    offset (min i j) i t + offset (min i j) j t = 1 := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [min_eq_left h.le]
    simp only [offset,hn.symm,if_false,if_true]
    ring
  rw [min_eq_right h.le]
  simp only [offset,hn,if_false,if_true]
  ring

private theorem offset_interpolate (ha : i ≤ j+1) (hb : j ≤ i+1) (hn : i ≠ j) (u : ℝ) :
    coordSegment i j (offset (min i j) i u) = u ∧
      offset (min i j) i (coordSegment i j u) = u := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [min_eq_left h.le,show j = i+1 by omega]
    simp only [offset,coordSegment,if_true,Nat.cast_add,Nat.cast_one]
    constructor <;> ring
  rw [min_eq_right h.le]
  simp only [offset,hn,if_false,coordSegment]
  rw [show i = j+1 by omega]
  push_cast
  constructor <;> ring

theorem complementary (hd : diagonal V x y) (z : Plane) :
    radius (base x y) (elbow x y) z + radius (base x y) (elbow y x) z = 2 := by
  obtain ⟨h₁,h₂⟩ := diagonal_ne hd
  simp only [radius,base,elbow]
  linarith only [offset_pair h₁ z.1,offset_pair h₂ z.2]

theorem diagonal_radius (hd : diagonal V x y) (t : ℝ) :
    radius (base x y) (elbow x y) (RouteBond.segment x y t) = 1 := by
  obtain ⟨h₁,h₂⟩ := diagonal_ne hd
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hd.1
  simp only [radius,base,elbow,RouteBond.segment]
  have h := offset_pair h₂ (coordSegment x.2 y.2 t)
  rw [(offset_interpolate h₅ h₆ h₂ t).2] at h
  rw [(offset_interpolate h₃ h₄ h₁ t).2]
  exact h

theorem radius_diagonal (hd : diagonal V x y) (hz : Interior (base x y) z)
    (hr : radius (base x y) (elbow x y) z = 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ RouteBond.segment x y t = z := by
  obtain ⟨h₁,h₂⟩ := diagonal_ne hd
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hd.1
  have ht := offset_open x.1 hz.1
  refine ⟨_,ht.1,ht.2,Prod.ext (offset_interpolate h₃ h₄ h₁ z.1).1 ?_⟩
  simp only [radius,base,elbow] at hr
  have he : offset (min x.1 y.1) x.1 z.1 = offset (min x.2 y.2) x.2 z.2 := by
    linarith only [hr,offset_pair h₂ z.2]
  simp only [RouteBond.segment,base,he]
  exact (offset_interpolate h₅ h₆ h₂ z.2).1

private theorem between_not_nat (hu : (i:ℝ) < u ∧ u < i+1) (j : ℕ) : u ≠ j := by
  intro h
  rw [h] at hu
  have h₁ : i < j := by exact_mod_cast hu.1
  have h₂ : j < i+1 := by exact_mod_cast hu.2
  omega

/-- For a divided cell, the added diagonal is the entire intersection
of the primal graph with the open unit square. -/
theorem divided_on_grid (hv : V ⊆ grid n) (hd : diagonal V x y)
    (hz : Interior (base x y) z) :
    OnGrid n V z ↔ radius (base x y) (elbow x y) z = 1 := by
  constructor
  · rintro (⟨a,_,rfl⟩ | ⟨a,_,b,_,ha,t,ht,ht',rfl⟩)
    · exact (between_not_nat hz.1 a.1 rfl).elim
    rcases ha with ⟨_,_,h₁|h₂⟩|ha
    · apply False.elim
      apply between_not_nat hz.1 b.1
      simp only [RouteBond.segment,h₁,fixed_coord]
    · apply False.elim
      apply between_not_nat hz.2 b.2
      simp only [RouteBond.segment,h₂,fixed_coord]
    obtain ⟨h₁,h₂,h₃⟩ := diagonal_interior ha ht ht'
    have he : base x y = base a b := interior_unique hz ⟨⟨h₁,h₂⟩,h₃⟩
    rcases diagonal_unique hd ha he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact diagonal_radius hd t
    · rw [← segment_reverse]
      exact diagonal_radius hd _
  intro hr
  obtain ⟨t,ht,ht',he⟩ := radius_diagonal hd hz hr
  exact .inr ⟨x,hv hd.2.1,y,hv hd.2.2.1,.inr hd,t,ht,ht',he⟩

end
end Paper.RouteDual
