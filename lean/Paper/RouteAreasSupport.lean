import Paper.RouteAreasReflect
import Paper.RouteAreasFlat

/-!
# Doubling the enclosed lattice sites by reflection

The support of the winding on the doubled trace consists of exactly
two disjoint copies of the original support. The reflected copy is
placed in the ambient integer lattice, even if the line is a side
of the physical domain. Only the unit-step property and closure are
needed to bound the rectangle of the doubled trace.
-/

set_option autoImplicit false

namespace Paper.RouteAreas
open ContourSplit ContourSplit.Winding ContourShape Finset
open FinalLayer (Point)

variable {W : Finset Point} {C : Finset Edge} {l : List Vertex} {p : Vertex}
  {b : Bool} {z n m : ℤ}

theorem opposite_empty (ho : oneSide b z l) (hw : wind l p.1 p.2 ≠ 0) :
    wind l (mirrorCell b z p).1 (mirrorCell b z p).2 = 0 := by
  by_contra h
  obtain ⟨a,ha,c,hc,h₁,h₂⟩ := straddles hw b
  obtain ⟨d,hd,e,he,h₃,h₄⟩ := straddles h b
  rw [mirrorCell,axis_line] at h₃ h₄
  rcases ho with h|h
  · have := h c hc
    have := h e he
    omega
  · have := h a ha
    have := h d hd
    omega

theorem disjoint_mirror (ho : oneSide b z l) (hn : ∀ p ∈ l, p ∈ box n) :
    Disjoint (region l n) ((region l n).image (mirrorCell b z)) := by
  rw [disjoint_left]
  intro p hp hm
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  exact (mem_region hn).mp hp (opposite_empty ho ((mem_region hn).mp hq))

theorem reflected_region (hc : List.Chain' step l) (hs : axis b (start l) = z)
    (hf : axis b (finish l) = z) (ho : oneSide b z l)
    (hn : ∀ p ∈ l, p ∈ box n) (hm : ∀ p ∈ doubled b z l, p ∈ box m) :
    region (doubled b z l) m = region l n ∪ (region l n).image (mirrorCell b z) := by
  ext p
  rw [mem_region hm,doubled_wind hc hs hf,mem_union,mem_region hn]
  constructor
  · intro h
    by_cases h₀ : wind l p.1 p.2 = 0
    · rw [h₀,zero_add] at h
      exact Or.inr (mem_image.mpr ⟨_,(mem_region hn).mpr h,mirrorCell_twice b z p⟩)
    · exact Or.inl h₀
  · rintro (h|h)
    · rw [opposite_empty ho h,add_zero]
      exact h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      have h := (mem_region hn).mp hq
      rw [opposite_empty ho h,zero_add,mirrorCell_twice b z q]
      exact h

theorem reflected_card (hc : List.Chain' step l) (hs : axis b (start l) = z)
    (hf : axis b (finish l) = z) (ho : oneSide b z l)
    (hn : ∀ p ∈ l, p ∈ box n) (hm : ∀ p ∈ doubled b z l, p ∈ box m) :
    (region (doubled b z l) m).card = 2 * (region l n).card := by
  rw [reflected_region hc hs hf ho hn hm,card_union_of_disjoint (disjoint_mirror ho hn),
    card_image_of_injective _ (mirrorCell_twice _ _).injective,two_mul]

theorem region_rectangle (hn : ∀ p ∈ l, p ∈ box n) : region l n ⊆ rectangle l :=
  fun _ h => wind_in_rectangle ((mem_region hn).mp h)

theorem doubled_rectangle (ha : Arc W C l) (hs : axis b (start l) = z)
    (hf : axis b (finish l) = z) (ho : oneSide b z l) (hn : ∀ p ∈ l, p ∈ box n) :
    2 * (region l n).card ≤ (rectangle (doubled b z l)).card ∧
      16 * (rectangle (doubled b z l)).card ≤ (2 * C.card)^2 := by
  obtain ⟨m,hm⟩ := box_exists (doubled b z l)
  rw [← reflected_card ha.chain hs hf ho hn hm,ha.card_edges,← doubled_length b z]
  exact ⟨card_le_card (region_rectangle hm),rectangle_area (doubled_chain ha.chain hf)
    (doubled_closed (trace_nonempty ha.toTrace) hs hf)⟩

theorem loop_region_area (hl : Loop W C l) (hn : ∀ p ∈ l, p ∈ box n) :
    16 * (region l n).card ≤ C.card ^ 2 :=
  (Nat.mul_le_mul_left _ (card_le_card (region_rectangle hn))).trans (loop_rectangle hl).2

theorem arc_region_area (ha : Arc W C l)
    (ho : Flat W C.card (start l) ∨ Flat W C.card (finish l)) (hn : ∀ p ∈ l, p ∈ box n) :
    8 * (region l n).card ≤ C.card ^ 2 := by
  obtain ⟨_,b,z,hs,hf,ho⟩ := ordinary_face ha ho
  obtain ⟨hx,hy⟩ := doubled_rectangle ha hs hf ho hn
  rw [mul_pow] at hy
  omega

theorem enclosed_le_region (W : Finset Point) (hn : ∀ p ∈ l, p ∈ box n) :
    (enclosed W l).card ≤ (region l n).card := by
  apply card_le_card_of_injOn pos
  · intro x hx
    exact (mem_region hn).mpr (level_mem (P := (· ≠ 0)) hx)
  · intro a _ c _ he
    simpa [pos,Prod.ext_iff] using he

theorem arc_area (ha : Arc W C l) (ho : Flat W C.card (start l) ∨ Flat W C.card (finish l)) :
    8 * (enclosed W l).card ≤ C.card ^ 2 := by
  obtain ⟨n,hn⟩ := box_exists l
  exact (Nat.mul_le_mul_left 8 (enclosed_le_region W hn)).trans (arc_region_area ha ho hn)

end Paper.RouteAreas
