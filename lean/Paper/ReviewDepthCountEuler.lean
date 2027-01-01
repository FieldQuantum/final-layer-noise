import Paper.ReviewDepthCountCorners

/-!
# Convex and concave vertices of the active slice

The row and column cancellations overlap only at vertices surrounded by
four active sites. Summing the four corner contributions therefore gives
the exact excess of convex over concave turns.
-/
set_option autoImplicit false

namespace Paper.ContourShape.Corners

open Finset Paper.DepthGeometry Paper.ContourSplit
open FinalLayer (Point)
open scoped Classical
noncomputable section

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {s t : ℤ}

private theorem local_decomposition (h : Slice ℓ V I a) (hs : s ∈ side V true)
    (ht : t ∈ side V false) :
    let n := turn (occupied (active V I a) (s,t))
    n = (if middle V a true s then n else 0) +
      (if middle V a false t then n else 0) + cornersAt V I a s t := by
  by_cases hx : middle V a true s
  · rw [corner_middle (I:=I) (.inl hx : middle V a true s ∨ middle V a false t)]
    by_cases hy : middle V a false t
    · rw [middle_both hx hy]
      simp [turn,flag]
    · simp [hy,hx]
  by_cases hy : middle V a false t
  · rw [corner_middle (I:=I) (.inr hy : middle V a true s ∨ middle V a false t)]
    simp [hy,hx]
  obtain ⟨e,he⟩ := zone.of_side hs hx
  obtain ⟨c,hc⟩ := zone.of_side ht hy
  simp [hx,hy,corner_turn h he hc]

private theorem one_corner (h : Slice ℓ V I a) (e c : Bool) :
    (∑ s ∈ side V true, ∑ t ∈ side V false, cornerTerm V I a s t e c) = 1 := by
  rw [sum_eq_single_of_mem _ (zone.in_side h (tip_zone V I a true e c))]
  · rw [sum_eq_single_of_mem _ (zone.in_side h (tip_zone V I a false c e))]
    · simp [cornerTerm,flag]
    · intro t _ ht
      simp [cornerTerm,flag,ht]
  · intro s _ hs
    simp [cornerTerm,flag,hs]

private theorem all_corners (h : Slice ℓ V I a) :
    (∑ s ∈ side V true, ∑ t ∈ side V false, cornersAt V I a s t) = 4 := by
  simp only [cornersAt,Fintype.sum_bool,sum_add_distrib,one_corner h]
  decide

def vertices (V : Box) := side V true ×ˢ side V false

theorem signed_sum (h : Slice ℓ V I a) :
    ∑ v ∈ vertices V, turn (occupied (active V I a) v) = 4 := by
  rw [vertices,sum_product]
  let n (s t : ℤ) := turn (occupied (active V I a) (s,t))
  calc
    _ = ∑ s ∈ side V true, ∑ t ∈ side V false,
        ((if middle V a true s then n s t else 0) +
         (if middle V a false t then n s t else 0) + cornersAt V I a s t) :=
        sum_congr rfl fun _ hs => sum_congr rfl fun _ ht => local_decomposition h hs ht
    _ = _ := by
      have hx : (∑ s ∈ side V true, ∑ t ∈ side V false,
          if middle V a true s then n s t else 0) = 0 := by
        apply sum_eq_zero
        intro s _
        by_cases hm : middle V a true s
        · simp only [if_pos hm]
          exact middle_sum (b:=false) h hm
        · simp [hm]
      have hy : (∑ s ∈ side V true, ∑ t ∈ side V false,
          if middle V a false t then n s t else 0) = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro t _
        by_cases hm : middle V a false t
        · simp only [if_pos hm]
          exact middle_sum (b:=true) h hm
        · simp [hm]
      simp only [sum_add_distrib,hx,hy,all_corners h,zero_add]

def convex (V : Box) (W : Finset Point) :=
  (vertices V).filter fun v => occupied W v = 1

def concave (V : Box) (W : Finset Point) :=
  (vertices V).filter fun v => occupied W v = 3

theorem convex_excess (h : Slice ℓ V I a) :
    (convex V (active V I a)).card = (concave V (active V I a)).card + 4 := by
  have he := signed_sum h
  unfold turn flag at he
  rw [sum_sub_distrib,sum_boole,sum_boole] at he
  have signed : ((convex V (active V I a)).card:ℤ) - (concave V (active V I a)).card = 4 := he
  omega

end
end Paper.ContourShape.Corners
