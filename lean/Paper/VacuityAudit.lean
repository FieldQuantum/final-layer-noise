import FinalLayer.Chain
import FinalLayer.Schedules

/-!
# Formal Vacuity Audit of the Original `FinalLayer` Interfaces

This module machine-checks two fatal definitional bugs in the original
`FinalLayer` library that render its Section II → IV interface chain
provably uninhabitable (`→ False`):

1. **Bug 1 (`LayerInput` at `r = 0` ⇒ `LayerBoxes → False`):**
   `LayerInput.run` requires both `tag : V → Fin r` and `e : ℕ → V × V`.
   When `r = 0`, `tag (e 0).1 : Fin 0` derives `False`. Because
   `LayerBoxes.localize` quantifies over all `W ⊆ grid N` (including `W = ∅`)
   and `LayerPattern` quantifies over all `5`-separated `T ⊆ W` (including
   `T = ∅`), every `LayerBoxes` is uninhabited and `PairRecords.region`
   can never be constructed.

2. **Bug 2 (`side x x` is `True` ⇒ `Round` and `MarkedSweep` are `False`):**
   `Animals.side` omits `x ≠ y`, so `spans` and `allSides` force every
   self-loop `(x, x) ∈ E`. Any interior vertex of a 2D grid therefore has
   at least 5 distinct incident edges (4 grid neighbors + 1 self-loop),
   contradicting `degree ≤ 4` in `Round` and `Sweep`. Consequently:
   - `Round V` is uninhabited whenever `V` contains an interior vertex;
   - `MarkedSweep d k` is uninhabited for all `d ≥ 2`, `k ≥ 1`;
   - Any `RectanglePaths Z M` with `d ≥ 2`, `k ≥ 1`, `n ≥ 1` has `count = 0`
     and `M ≤ 0`.
-/

set_option autoImplicit false
namespace Paper.VacuityAudit
open Finset MeasureTheory FinalLayer
noncomputable section

/-- Bug 1a: `LayerInput` is uninhabitable at `r = 0`. -/
theorem layerInput_zero_false {loss y : ℝ} : ¬ LayerInput 0 loss y := by
  intro h
  cases h with
  | run _ _ _ _ _ _ tag _ e _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact Fin.elim0 (tag (e 0).1)

/-- Bug 1b: `LayerEndpoint` is uninhabitable at `r = 0`. -/
theorem layerEndpoint_zero_false {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Ω → ℝ} {C : ℕ} {loss : ℝ} :
    ¬ LayerEndpoint ν g C 0 loss := by
  intro h
  cases h with
  | records _ _ _ _ _ _ _ layers =>
    exact layerInput_zero_false layers

/-- Bug 1c: `LayerBoxes` is provably empty for every choice of parameters. -/
theorem layerBoxes_false {Ω I X : Type} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [DecidableEq X]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {m : Ω → Finset I → ℝ} {i j : I} {N : ℕ} {B : Finset I → Labels} :
    ¬ Nonempty (LayerBoxes ν m i j N B X) := by
  rintro ⟨hb⟩
  obtain ⟨F, U, J, _, hF, hJ, hP⟩ := hb.localize ∅ (empty_subset _)
  have hEmpty : J (F ∅ ∪ F ∅) := (hJ ∅ ∅).mp (empty_subset _)
  obtain ⟨A, hA⟩ := hP (F ∅) (hF ∅) (F ∅) (hF ∅) hEmpty
  have hsep : separated 5 (∅ : Labels) := by
    intro x hx
    exact absurd hx (not_mem_empty x)
  have h0 := (hA ∅ Subset.rfl hsep).1
  simp only [empty_inter, card_empty] at h0
  exact layerEndpoint_zero_false h0

/-- Bug 2a: `FinalLayer.side` is reflexive (`side x x` holds for every point `x`). -/
theorem side_self (x : Point) : side x x := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, Or.inl rfl⟩ <;> omega

/-- Bug 2b: `allSides V E` forces every self-loop `(x, x) ∈ E`. -/
theorem allSides_self_loop {V : Labels} {E : Finset Edge}
    (h : allSides V E) {x : Point} (hx : x ∈ V) : (x, x) ∈ E := by
  rcases h x hx x hx (side_self x) with h1 | h1 <;> exact h1

/-- Bug 2c: `spans V E roots` forces every self-loop `(x, x) ∈ E`. -/
theorem spans_self_loop {V roots : Labels} {E : Finset Edge}
    (h : spans V E roots) {x : Point} (hx : x ∈ V) : (x, x) ∈ E :=
  allSides_self_loop h.1 hx

private def hasInterior (V : Labels) (c : Point) : Prop :=
  1 ≤ c.1 ∧ 1 ≤ c.2 ∧
  c ∈ V ∧
  (c.1 - 1, c.2) ∈ V ∧ (c.1 + 1, c.2) ∈ V ∧
  (c.1, c.2 - 1) ∈ V ∧ (c.1, c.2 + 1) ∈ V

private lemma edge_between_incident {V : Labels} {E : Finset Edge}
    (h : allSides V E) {c y : Point} (hc : c ∈ V) (hy : y ∈ V) (hs : side c y) :
    ∃ e ∈ incident E c, (e = (c, y) ∨ e = (y, c)) := by
  rcases h c hc y hy hs with h1 | h2
  · exact ⟨(c, y), mem_filter.mpr ⟨h1, Or.inl rfl⟩, Or.inl rfl⟩
  · exact ⟨(y, c), mem_filter.mpr ⟨h2, Or.inr rfl⟩, Or.inr rfl⟩

/-- Bug 2d: Any interior vertex of `V` has at least 5 distinct edges in `incident E c`
whenever `allSides V E` holds (4 distinct neighbor edges plus the forced self-loop). -/
theorem interior_degree_ge_five {V : Labels} {E : Finset Edge}
    (h : allSides V E) {c : Point} (hi : hasInterior V c) :
    5 ≤ (incident E c).card := by
  rcases hi with ⟨hx, hy, hc, hL, hR, hD, hU⟩
  have hSelf : (c, c) ∈ incident E c :=
    mem_filter.mpr ⟨allSides_self_loop h hc, Or.inl rfl⟩
  have sL : side c (c.1 - 1, c.2) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, Or.inr rfl⟩ <;> omega
  have sR : side c (c.1 + 1, c.2) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, Or.inr rfl⟩ <;> omega
  have sD : side c (c.1, c.2 - 1) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, Or.inl rfl⟩ <;> omega
  have sU : side c (c.1, c.2 + 1) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, Or.inl rfl⟩ <;> omega
  obtain ⟨eL, heL, hEqL⟩ := edge_between_incident h hc hL sL
  obtain ⟨eR, heR, hEqR⟩ := edge_between_incident h hc hR sR
  obtain ⟨eD, heD, hEqD⟩ := edge_between_incident h hc hD sD
  obtain ⟨eU, heU, hEqU⟩ := edge_between_incident h hc hU sU
  let S : Finset Edge := {(c, c), eL, eR, eD, eU}
  have hSub : S ⊆ incident E c := by
    intro e he
    simp only [S, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hSelf
    · exact heL
    · exact heR
    · exact heD
    · exact heU
  have hCard : S.card = 5 := by
    have n0L : (c, c) ≠ eL := by intro hq; rcases hEqL with rfl | rfl <;> simp [Prod.ext_iff] at hq <;> omega
    have n0R : (c, c) ≠ eR := by intro hq; rcases hEqR with rfl | rfl <;> simp [Prod.ext_iff] at hq
    have n0D : (c, c) ≠ eD := by intro hq; rcases hEqD with rfl | rfl <;> simp [Prod.ext_iff] at hq <;> omega
    have n0U : (c, c) ≠ eU := by intro hq; rcases hEqU with rfl | rfl <;> simp [Prod.ext_iff] at hq
    have nLR : eL ≠ eR := by intro hq; rcases hEqL with rfl | rfl <;> rcases hEqR with rfl | rfl <;> simp [Prod.ext_iff] at hq
    have nLD : eL ≠ eD := by intro hq; rcases hEqL with rfl | rfl <;> rcases hEqD with rfl | rfl <;> simp [Prod.ext_iff] at hq <;> omega
    have nLU : eL ≠ eU := by intro hq; rcases hEqL with rfl | rfl <;> rcases hEqU with rfl | rfl <;> simp [Prod.ext_iff] at hq
    have nRD : eR ≠ eD := by intro hq; rcases hEqR with rfl | rfl <;> rcases hEqD with rfl | rfl <;> simp [Prod.ext_iff] at hq
    have nRU : eR ≠ eU := by intro hq; rcases hEqR with rfl | rfl <;> rcases hEqU with rfl | rfl <;> simp [Prod.ext_iff] at hq
    have nDU : eD ≠ eU := by intro hq; rcases hEqD with rfl | rfl <;> rcases hEqU with rfl | rfl <;> simp [Prod.ext_iff] at hq
    simp [S, n0L, n0R, n0D, n0U, nLR, nLD, nLU, nRD, nRU, nDU]
  calc 5 = S.card := hCard.symm
    _ ≤ (incident E c).card := card_le_card hSub

/-- Bug 2e: `FinalLayer.Round V` is uninhabited whenever `V` contains any vertex
with all four grid neighbors (e.g. any `3 × 3` subrectangle). -/
theorem round_with_interior_false {V : Labels} {c : Point}
    (hx : 1 ≤ c.1) (hy : 1 ≤ c.2)
    (hc : c ∈ V) (hL : (c.1 - 1, c.2) ∈ V) (hR : (c.1 + 1, c.2) ∈ V)
    (hD : (c.1, c.2 - 1) ∈ V) (hU : (c.1, c.2 + 1) ∈ V) :
    ¬ Nonempty (Round V) := by
  rintro ⟨r⟩
  have h5 := interior_degree_ge_five r.span.1 ⟨hx, hy, hc, hL, hR, hD, hU⟩
  have h4 := r.degree c
  omega

private lemma exists_interior_of_span3 {S : Finset ℕ} (hcard : 3 ≤ S.card) :
    ∃ a b c : ℕ, a ∈ S ∧ c ∈ S ∧ a < b ∧ b < c := by
  have hne : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hne
  let c := S.max' hne
  have ha : a ∈ S := min'_mem S hne
  have hc : c ∈ S := max'_mem S hne
  have hsub : S ⊆ Icc a c := by
    intro x hx
    exact mem_Icc.mpr ⟨min'_le S x hx, le_max' S x hx⟩
  have hle : 3 ≤ (Icc a c).card := hcard.trans (card_le_card hsub)
  rw [Nat.card_Icc] at hle
  exact ⟨a, a + 1, c, ha, hc, by omega, by omega⟩

/-- Bug 2f: `FinalLayer.MarkedSweep d k` is provably empty for ALL `d ≥ 2` and `k ≥ 1`. -/
theorem markedSweep_false {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ¬ Nonempty (MarkedSweep d k) := by
  rintro ⟨s⟩
  have hpos : 0 < s.black.indices.card := by
    have hc := s.black.count
    omega
  obtain ⟨i, hi⟩ := card_pos.mp hpos
  have hxCard : 3 ≤ ((s.black.box i).image (coord true)).card := by
    have := s.black.size i hi true
    omega
  have hyCard : 3 ≤ ((s.black.box i).image (coord false)).card := by
    have := s.black.size i hi false
    omega
  obtain ⟨x0, xm, x1, hx0, hx1, hlt_x0, hlt_x1⟩ := exists_interior_of_span3 hxCard
  obtain ⟨y0, ym, y1, hy0, hy1, hlt_y0, hlt_y1⟩ := exists_interior_of_span3 hyCard
  obtain ⟨px0, hpx0, rfl⟩ := mem_image.mp hx0
  obtain ⟨px1, hpx1, rfl⟩ := mem_image.mp hx1
  obtain ⟨py0, hpy0, rfl⟩ := mem_image.mp hy0
  obtain ⟨py1, hpy1, rfl⟩ := mem_image.mp hy1
  simp only [coord, Bool.false_eq_true, ↓reduceIte] at hlt_x0 hlt_x1 hlt_y0 hlt_y1
  have hin : ∀ p ∈ s.black.box i, p ∈ s.V := s.black.inside i hi
  have hLL : (px0.1, py0.2) ∈ s.V := s.closed px0 (hin px0 hpx0) py0 (hin py0 hpy0)
  have hUR : (px1.1, py1.2) ∈ s.V := s.closed px1 (hin px1 hpx1) py1 (hin py1 hpy1)
  have hbox : ∀ p : Point, px0.1 ≤ p.1 → p.1 ≤ px1.1 → py0.2 ≤ p.2 → p.2 ≤ py1.2 → p ∈ s.V :=
    fun p a b c d => s.rect _ hLL _ hUR p a b c d
  have hInt : hasInterior s.V (xm, ym) := by
    refine ⟨by omega, by omega,
      hbox (xm, ym) (by omega) (by omega) (by omega) (by omega),
      hbox (xm - 1, ym) (by omega) (by omega) (by omega) (by omega),
      hbox (xm + 1, ym) (by omega) (by omega) (by omega) (by omega),
      hbox (xm, ym - 1) (by omega) (by omega) (by omega) (by omega),
      hbox (xm, ym + 1) (by omega) (by omega) (by omega) (by omega)⟩
  have h5 := interior_degree_ge_five s.all hInt
  have h4 := s.sweep.degree (xm, ym)
  omega

/-- Bug 2g: Any `RectanglePaths Z M` with `d ≥ 2`, `k ≥ 1`, `n ≥ 1` must have
`count = 0`, forcing `M ≤ 0`. -/
theorem rectanglePaths_forced_zero {Z M : ℝ} (p : RectanglePaths Z M)
    (hd : 2 ≤ p.d) (hk : 1 ≤ p.k) (hn : 1 ≤ p.n) :
    p.count = 0 ∧ M ≤ 0 := by
  have hzero : p.count = 0 := by
    by_contra hne
    have hpos : 0 < p.count := Nat.pos_of_ne_zero hne
    exact markedSweep_false hd hk ⟨p.path ⟨0, hpos⟩ ⟨0, hn⟩⟩
  refine ⟨hzero, ?_⟩
  have hb := p.branch
  have hsum : ∑ a : Fin p.count, p.w a * (4/5 : ℝ) ^ (∑ j, updates (p.path a j)) = 0 := by
    apply sum_eq_zero
    intro a _
    exact absurd a.isLt (by omega)
  linarith

end
end Paper.VacuityAudit
