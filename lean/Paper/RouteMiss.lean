import Paper.DepthGeometryZero

/-!
# The two one-change tests for a neighboring miss (SM 3000)

The parameter `b` indexes the lines through the missed wall. Swapping it
with `!b` applies exactly the same argument to a perpendicular line.
-/

set_option autoImplicit false

namespace Paper.DepthGeometry.MissGrid

open FinalLayer Finset

noncomputable section

variable {B : Box} {S : Finset Point} {b : Bool} {a z i j w t : ℕ}

/-- Either all mixed lines under consideration cost at least two changes
each, or one of the lines has exactly one change. -/
theorem twice_or_one {I : Finset ℕ} (hm : I ⊆ mixed B.sites S b) :
    2 * I.card ≤ (cuts B.sites S b).card ∨
      ∃ i ∈ I, (lineCuts B.sites S b i).card = 1 := by
  by_cases h : ∀ i ∈ I, 2 ≤ (lineCuts B.sites S b i).card
  · exact Or.inl (pay_lines h)
  push_neg at h
  obtain ⟨i,hi,hu⟩ := h
  have hp := card_pos.mpr (lineCuts_nonempty.mpr (hm hi))
  exact Or.inr ⟨i,hi,by omega⟩

/-- In a line with one change, a zero extends to an actual end of the core.
The two intervals include the starting site. -/
theorem one_change_ray (hi : i ∈ B.axis b) (hj : j ∈ B.axis (!b))
    (hz : atLine b i j ∉ S) (hu : (lineCuts B.sites S b i).card = 1) :
    (∀ x ∈ Icc (B.lo (!b)) j, atLine b i x ∉ S) ∨
    (∀ x ∈ Icc j (B.hi (!b)), atLine b i x ∉ S) := by
  by_contra! h
  obtain ⟨⟨l,hl,hl₁⟩,r,hr,hr₁⟩ := h
  rw [mem_Icc] at hl hr
  rw [Box.mem_axis] at hj
  have h₂ := two_changes (S := S) hi (Box.mem_axis.mpr hj)
    (Box.mem_axis.mpr ⟨hl.1,hl.2.trans hj.2⟩)
    (Box.mem_axis.mpr ⟨hj.1.trans hr.1,hr.2⟩) hl.2 hr.1
    (fun he => hz (he.mp hl₁)) (fun he => hz (he.mpr hr₁))
  omega

/-- Keep only the part of the ray strictly outside the interval `[a,z]`.
It gives at least `t` distinct mixed perpendicular lines. For the first
application the interval is a singleton, for the second it is the whole
span of the block. -/
theorem one_change_beyond (hc : Common B S True) (hi : i ∈ B.axis b)
    (hj : j ∈ Icc a z) (hl : B.lo (!b) + t ≤ a) (hr : z + t ≤ B.hi (!b))
    (hz : atLine b i j ∉ S) (hu : (lineCuts B.sites S b i).card = 1) :
    ∃ D ⊆ B.axis (!b), Disjoint (Icc a z) D ∧ t ≤ D.card ∧
      D ⊆ mixed B.sites S (!b) ∧ ∀ k ∈ D, atLine b i k ∉ S := by
  rw [mem_Icc] at hj
  have hD : ∃ D ⊆ B.axis (!b), Disjoint (Icc a z) D ∧ t ≤ D.card ∧
      ∀ k ∈ D, atLine b i k ∉ S := by
    rcases one_change_ray hi (Box.mem_axis.mpr (by omega)) hz hu with h | h
    · refine ⟨Ico (B.lo (!b)) a, ?_, disjoint_left.mpr ?_, by rw [Nat.card_Ico]; omega, ?_⟩
      · intro k hk
        rw [mem_Ico] at hk
        exact Box.mem_axis.mpr (by omega)
      · intro k hk hk'
        exact not_lt.mpr (mem_Icc.mp hk).1 (mem_Ico.mp hk').2
      · intro k hk
        rw [mem_Ico] at hk
        exact h k (mem_Icc.mpr (by omega))
    · refine ⟨Ioc z (B.hi (!b)), ?_, disjoint_left.mpr ?_, by rw [Nat.card_Ioc]; omega, ?_⟩
      · intro k hk
        rw [mem_Ioc] at hk
        exact Box.mem_axis.mpr (by omega)
      · intro k hk hk'
        exact not_lt.mpr (mem_Icc.mp hk).2 (mem_Ioc.mp hk').1
      · intro k hk
        rw [mem_Ioc] at hk
        exact h k (mem_Icc.mpr (by omega))
  obtain ⟨D,hD,hdis,hcard,hzero⟩ := hD
  refine ⟨D,hD,hdis,hcard,?_,hzero⟩
  intro k hk
  have hm := hc.mixed_of_opposite (Box.mem_line.mpr ⟨hi,hD hk⟩)
    (fun he => hzero k hk (he.mpr trivial)) (!b)
  simpa only [coord_other] using hm

/-- Count first the rows meeting the segment, then the columns along a
one-change row. A one-change column adds rows *outside* the original span.
When a physical side is present, taking `t = 0` stops after the first ray. -/
theorem neighbor_changes (hs : ZeroSegment B S b a z j) (hc : Common B S True)
    (hl : B.lo (!b) + w ≤ j) (hr : j + w ≤ B.hi (!b))
    (htl : B.lo b + t ≤ a) (htr : z + t ≤ B.hi b) :
    let m := (Icc a z).card
    let rows := (cuts B.sites S b).card
    let cols := (cuts B.sites S (!b)).card
    2 * m ≤ rows ∨ (m ≤ rows ∧ w ≤ cols ∧ (2 * w ≤ cols ∨ m + t ≤ rows)) := by
  have hm := hs.mixed_span hc
  rcases twice_or_one hm with h | ⟨i,hi,hi₁⟩
  · exact Or.inl h
  obtain ⟨D,hD,_,hw,hcols,hzero⟩ := one_change_beyond hc (hs.span hi)
    (mem_Icc.mpr ⟨le_rfl,le_rfl⟩) hl hr (hs.zero i hi) hi₁
  have hrows := (card_le_card hm).trans (mixed_le _ _ _)
  refine Or.inr ⟨hrows,hw.trans ((card_le_card hcols).trans (mixed_le _ _ _)),?_⟩
  by_cases ht : t = 0
  · exact Or.inr (by simpa only [ht,add_zero] using hrows)
  rcases twice_or_one hcols with h | ⟨k,hk,hk₁⟩
  · exact Or.inl ((Nat.mul_le_mul_left _ hw).trans h)
  have hk₀ : atLine (!b) k i ∉ S := by
    rw [← line_swap]
    exact hzero k hk
  obtain ⟨R,_,hdis,htR,hmix,_⟩ := one_change_beyond hc (hD hk) hi
    (by simpa using htl) (by simpa using htr) hk₀ hk₁
  simp only [Bool.not_not] at hmix
  have hcard := card_le_card (union_subset hm hmix)
  rw [card_union_of_disjoint hdis] at hcard
  exact Or.inr ((Nat.add_le_add_left htR _).trans (hcard.trans (mixed_le _ _ _)))

end

end Paper.DepthGeometry.MissGrid
