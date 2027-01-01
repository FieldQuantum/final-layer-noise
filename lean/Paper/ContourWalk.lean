import Paper.ContourWalkCover
import Paper.ContourWalkGeometry
import Paper.ContourSplitArea

/-!
# Physical contour counts for a matching-aligned slice

The catalogue consists of unoriented physical edge sets. The bounds
below incorporate the winding-area test, alignment with the preceding
matching, and both orientations at coincident boundary endpoints.
-/
set_option autoImplicit false

namespace Paper.ContourWalk
open ContourSplit Finset

variable {W : Finset FinalLayer.Point} {A P J c : ℕ} {m : Fin 4}
    {C : Finset Edge} {v : List Vertex} {θ : ℝ}

theorem enclosed_loop (h : C ∈ catalogue W m θ) (hl : Loop W C v) :
    16 * (Winding.enclosed W v).card ≤ C.card^2 := by
  have h₁ := Winding.enclosed_card ⟨v,Or.inl hl⟩ hl.toTrace hl.straight
  rw [abs_eq_max_neg] at h₁
  have h₂ : (Winding.enclosed W v).card ≤ (area v).natAbs := by omega
  exact (Nat.mul_le_mul_left _ h₂).trans (physical_loop_bound h hl)

theorem enclosed_arc (h : C ∈ catalogue W m θ) (ha : Arc W C v)
    (hs : straight W (start v) (finish v)) :
    8 * (Winding.enclosed W v).card ≤ C.card^2 := by
  have h₁ := Winding.enclosed_card ⟨v,Or.inr ha⟩ ha.toTrace hs
  rw [abs_eq_max_neg] at h₁
  have h₂ : (Winding.enclosed W v).card ≤ (area v).natAbs := by omega
  exact (Nat.mul_le_mul_left _ h₂).trans (physical_arc_bound h ha hs)

theorem counts (chart : ContourShape.Chart W A P J) (hc : 867 ≤ c) :
    ContourPressure.Counts card (catalogue W m (c / 1000 : ℝ)) c A P J :=
  counts_of_survival chart hc
    (fun _ h _ hl _ => survivor_loop_area h hl)
    (fun _ h _ ha _ hs => survivor_arc_area h ha hs)

end Paper.ContourWalk
