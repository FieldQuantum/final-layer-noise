import Paper.ContourShape

/-!
# Turning counts along two neighbouring rows

At each lattice vertex, one occupied quadrant is a convex corner and
three occupied quadrants form a concave corner. Along two overlapping
integer intervals in consecutive rows, their signed contributions cancel.
-/
set_option autoImplicit false

namespace Paper.ContourShape.Corners

open Finset Paper.DepthGeometry Paper.ContourSplit
open FinalLayer (Point)

def flag (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def pair (l u s : ℤ) := flag (l ≤ s ∧ s < u) + flag (l ≤ s-1 ∧ s-1 < u)

def turn (n : ℤ) := flag (n = 1) - flag (n = 3)

theorem pair_range (l u s : ℤ) : 0 ≤ pair l u s ∧ pair l u s ≤ 2 := by
  unfold pair flag
  split_ifs <;> omega

theorem pair_one {l u : ℤ} (h : l < u) (s : ℤ) : pair l u s = 1 ↔ s = l ∨ s = u := by
  unfold pair flag
  split_ifs <;> omega

private theorem turn_add {a b : ℤ} (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2) :
    turn (a+b) = (if a = 1 then 1-b else 0) + (if b = 1 then 1-a else 0) := by
  unfold turn flag
  split_ifs <;> omega

private theorem sum_pair {l u x y : ℤ} (hl : x ≤ l) (hu : u ≤ y) (h : l < u)
    (f : ℤ → ℤ) :
    (∑ s ∈ Icc x y, if pair l u s = 1 then f s else 0) = f l + f u := by
  have he (s : ℤ) : (if pair l u s = 1 then f s else 0) =
      (if s = l then f s else 0) + (if s = u then f s else 0) := by
    have := pair_one h s
    split_ifs <;> first | rfl | omega
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos (mem_Icc.mpr ⟨hl,by omega⟩),
    if_pos (mem_Icc.mpr ⟨by omega,hu⟩)]

private theorem lower_cancel {l u l' u' : ℤ}
    (hu : l' < u) (hu' : l < u') :
    pair l u l' + pair l' u' l = 2 := by
  simp only [pair,flag]
  split_ifs <;> omega

private theorem upper_cancel {l u l' u' : ℤ}
    (hu : l' < u) (hu' : l < u') :
    pair l u u' + pair l' u' u = 2 := by
  simp only [pair,flag]
  split_ifs <;> omega

theorem two_intervals {l u l' u' x y : ℤ}
    (h : x ≤ l ∧ l < u ∧ u ≤ y) (h' : x ≤ l' ∧ l' < u' ∧ u' ≤ y)
    (hu : l' < u) (hu' : l < u') :
    ∑ s ∈ Icc x y, turn (pair l u s + pair l' u' s) = 0 := by
  simp_rw [turn_add (pair_range _ _ _) (pair_range _ _ _)]
  rw [sum_add_distrib,sum_pair h.1 h.2.2 h.2.1,sum_pair h'.1 h'.2.2 h'.2.1]
  linarith only [lower_cancel hu hu',upper_cancel hu hu']

open scoped Classical
noncomputable section

def seen (W : Finset Point) (v : Vertex) : ℤ := flag (cell W v)

def occupied (W : Finset Point) (v : Vertex) : ℤ :=
  seen W v + seen W (v.1-1,v.2) + seen W (v.1,v.2-1) + seen W (v.1-1,v.2-1)

def side (V : Box) (b : Bool) := Icc (foot V b) (top V b)

def middle (V : Box) (a : Bool → ℕ) (b : Bool) (s : ℤ) : Prop :=
  foot V b + depth a b < s ∧ s < top V b - depth a b

def zone (V : Box) (a : Bool → ℕ) (b e : Bool) (s : ℤ) : Prop :=
  if e then top V b - depth a b ≤ s ∧ s ≤ top V b
  else foot V b ≤ s ∧ s ≤ foot V b + depth a b

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {s t : ℤ} {b e : Bool}

theorem occupied_line (W : Finset Point) (b : Bool) (s t : ℤ) :
    occupied W (line b s t) =
      (seen W (line b s t)+seen W (line b (s-1) t)) +
      (seen W (line b s (t-1))+seen W (line b (s-1) (t-1))) := by
  cases b <;> simp only [occupied,line,Bool.false_eq_true,↓reduceIte] <;> ring

private theorem middle_pair (ht : middle V a (!b) t) (s r : ℤ) (hr : r = t ∨ r = t-1) :
    seen (active V I a) (line b s r) + seen (active V I a) (line b (s-1) r) =
      pair (level V I a ⟨b,false⟩ r) (level V I a ⟨b,true⟩ r) s := by
  have hi (z : ℤ) : band V I a (!b) z r := by
    apply band.inner
    unfold middle at ht
    omega
  simp only [seen,flag,line_cell,hi,and_true]
  unfold band pair flag
  split_ifs <;> rfl

theorem middle_sum (h : Slice ℓ V I a) (ht : middle V a (!b) t) :
    ∑ s ∈ side V b, turn (occupied (active V I a) (line b s t)) = 0 := by
  simp_rw [occupied_line,middle_pair ht _ t (.inl rfl),middle_pair ht _ (t-1) (.inr rfl)]
  have := h.room b
  have := lower_bounds V I a b t
  have := lower_bounds V I a b (t-1)
  have := upper_bounds V I a b t
  have := upper_bounds V I a b (t-1)
  apply two_intervals <;> omega

theorem middle_both (hs : middle V a true s) (ht : middle V a false t) :
    occupied (active V I a) (s,t) = 4 := by
  have hc (i j : ℤ) (hi : i = s ∨ i = s-1) (hj : j = t ∨ j = t-1) :
      seen (active V I a) (i,j) = 1 := by
    unfold seen flag
    apply if_pos
    change cell _ (line true i j)
    rw [line_cell]
    unfold middle at hs ht
    constructor <;> apply band.inner <;> first | omega | (simp only [Bool.not_true]; omega)
  rw [occupied]
  simp only
  rw [hc s t (.inl rfl) (.inl rfl),hc _ _ (.inr rfl) (.inl rfl),
      hc _ _ (.inl rfl) (.inr rfl),hc _ _ (.inr rfl) (.inr rfl)]
  decide

end
end Paper.ContourShape.Corners
