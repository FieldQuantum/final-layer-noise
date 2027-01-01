import Paper.ContourSplitLevels

/-!
# Exact area and erasure of a simple physical contour

The full lattice support of the winding function has cardinality equal to
the absolute signed area. Restricting this support to the active cells can
only reduce the number of flips. The cut on the shared edges is unchanged.
Hence no geometric hypothesis on the exterior of the slice is necessary
beyond the condition on the straight closing segment.
-/

set_option autoImplicit false

namespace Paper.ContourSplit

open Finset
open FinalLayer (Point)

noncomputable section

variable {W : Finset Point} {C : Finset Edge} {l : List Vertex}
  {n : ℤ} {θ : ℝ} {m : Fin 4}

namespace Winding

def region (l : List Vertex) (n : ℤ) : Finset Vertex :=
  (box n).filter fun p => wind l p.1 p.2 ≠ 0

theorem mem_region (hn : ∀ a ∈ l, a ∈ box n) {p : Vertex} :
    p ∈ region l n ↔ wind l p.1 p.2 ≠ 0 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  by_contra he
  exact h (wind_outside hn he)

theorem region_area (hc : Contour W C) (ht : Trace C l)
    (hs : straight W (start l) (finish l)) (hn : ∀ a ∈ l, a ∈ box n) :
    ((region l n).card : ℤ) = |area l| := by
  have hcount : ((region l n).card : ℤ) = ∑ p ∈ box n, |wind l p.1 p.2| := by
    rw [region,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro p _
    have h := unit_wind hc ht hs p.1 p.2
    rw [abs_eq_max_neg]
    split <;> omega
  rw [hcount,← mass hn]
  rcases one_sign hc ht hs with hp|hn'
  · rw [abs_of_nonneg (sum_nonneg fun p _ => hp p.1 p.2)]
    exact sum_congr rfl fun p _ => abs_of_nonneg (hp p.1 p.2)
  · rw [abs_of_nonpos (sum_nonpos fun p _ => hn' p.1 p.2),← sum_neg_distrib]
    exact sum_congr rfl fun p _ => abs_of_nonpos (hn' p.1 p.2)

theorem support_nonempty (hc : Contour W C) (ht : Trace C l)
    (hs : straight W (start l) (finish l)) : ∃ i j, wind l i j ≠ 0 := by
  by_contra! h
  obtain ⟨e,he⟩ := hc.nonempty
  have hi := hc.shared he
  obtain ⟨i,j,rfl|rfl⟩ := internal_cases hi
  · have hd := ((across_horizontal ht hs (.inl hi)).resolve_left (fun h => h.1 he)).2
    simp [h] at hd
  · have hd := ((across_vertical ht hs (.inl hi)).resolve_left (fun h => h.1 he)).2
    simp [h] at hd

/-- The enclosed active sites are obtained by restricting the support of
the winding function to the actual slice. -/
def enclosed (W : Finset Point) (l : List Vertex) := level W l (· ≠ 0)

theorem enclosed_walls (hc : Contour W C) (ht : Trace C l)
    (hs : straight W (start l) (finish l)) : walls W (enclosed W l) = C :=
  level_walls (P := (· ≠ 0)) hc ht hs (by simp) (support_nonempty hc ht hs)

theorem level_mem {P : ℤ → Prop} {p : Point} (hp : p ∈ level W l P) :
    P (wind l p.1 p.2) := by
  classical
  exact (mem_filter.mp hp).2

theorem enclosed_card (hc : Contour W C) (ht : Trace C l)
    (hs : straight W (start l) (finish l)) : ((enclosed W l).card : ℤ) ≤ |area l| := by
  classical
  obtain ⟨n,hn⟩ := box_exists l
  rw [← region_area hc ht hs hn]
  have hle : (enclosed W l).card ≤ (region l n).card := by
    apply card_le_card_of_injOn pos
    · intro p hp
      exact (mem_region hn).mpr (level_mem (P := (· ≠ 0)) hp)
    · intro a _ b _ he
      simpa [pos,Prod.ext_iff] using he
  exact_mod_cast hle

end Winding

theorem removable_of_area (hc : Contour W C) (ht : Trace C l)
    (hs : straight W (start l) (finish l))
    (ha : |(area l : ℝ)| * Real.log 2 ≤ θ * C.card) : Removable W θ C := by
  refine ⟨Winding.enclosed W l,Winding.level_subset _ _ _,
    Winding.enclosed_walls hc ht hs,?_⟩
  have hle : ((Winding.enclosed W l).card : ℝ) ≤ |(area l : ℝ)| := by
    exact_mod_cast Winding.enclosed_card hc ht hs
  exact (mul_le_mul_of_nonneg_right hle (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans ha

theorem Loop.straight (hl : Loop W C l) : straight W (start l) (finish l) := by
  rw [hl.closed]
  exact .inl ⟨rfl,by simp; intros; omega⟩

theorem Loop.removable (hl : Loop W C l)
    (ha : |(area l : ℝ)| * Real.log 2 ≤ θ * C.card) : Removable W θ C :=
  removable_of_area ⟨l,.inl hl⟩ hl.toTrace hl.straight ha

theorem Arc.removable (hl : Arc W C l) (hs : straight W (start l) (finish l))
    (ha : |(area l : ℝ)| * Real.log 2 ≤ θ * C.card) : Removable W θ C :=
  removable_of_area ⟨l,.inr hl⟩ hl.toTrace hs ha

theorem survivor_loop_area (hc : C ∈ catalogue W m θ) (hl : Loop W C l) :
    θ * C.card < |(area l : ℝ)| * Real.log 2 :=
  lt_of_not_ge fun ha => (mem_catalogue.mp hc).2.2 (hl.removable ha)

theorem survivor_arc_area (hc : C ∈ catalogue W m θ) (hl : Arc W C l)
    (hs : straight W (start l) (finish l)) :
    θ * C.card < |(area l : ℝ)| * Real.log 2 :=
  lt_of_not_ge fun ha => (mem_catalogue.mp hc).2.2 (hl.removable hs ha)

end

end Paper.ContourSplit
