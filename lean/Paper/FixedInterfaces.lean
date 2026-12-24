import FinalLayer.LayerBoxes
import FinalLayer.Chain

/-!
# Repaired, Non-Vacuous Section II Interfaces (`Paper.FixedInterfaces`)

In `Paper.VacuityAudit`, we proved in Lean's kernel two fatal uninhabitability bugs
in `FinalLayer/`:
1. **Bug #1 (`layerBoxes_false`):** `FinalLayer.LayerInput.run` requires `tag : V → Fin r`
   together with `e : ℕ → V × V`, forcing `V` to be both empty and nonempty when `r = 0`,
   while `FinalLayer.LayerBoxes.localize` quantifies over all `W ⊆ grid N` (including `W = ∅`).
2. **Bug #2 (`markedSweep_false`, `round_with_interior_false`):** `FinalLayer.side x y`
   omits `x ≠ y`, forcing self-loops `(x, x)` into every edge set satisfying `allSides` or
   `spans`, which makes interior 2D grid vertices have degree `≥ 5`, contradicting
   `Sweep.degree ≤ 4` and `Round.degree ≤ 4`.

This module defines the strictly repaired, non-vacuous versions of all Section II interfaces:
- `strictSide x y := side x y ∧ x ≠ y` (irreflexive 4-neighbor adjacency on `ℕ × ℕ`),
- `strictAllSides`, `strictSpans`, `StrictRound`, `StrictForwardStep`, `StrictForward`,
  `StrictSchedule`, `StrictBoxes`, `StrictMarkedSweep`, `StrictRectanglePaths`,
  `StrictBoxSchedule`, `StrictRectangleData`,
- `StrictProjectedMoment`, `StrictLocalProjection`, `StrictLayerInput` (with a separate
  `empty` constructor when `r = 0`), `StrictLayerEndpoint`, `StrictLayerPattern`,
  `StrictLayerBoxes`, `StrictPairRecords`, `StrictRegionalHistory`, `StrictRegionalSite`.

We prove:
1. **Explicit Inhabitability** (direct contrast with `Paper.VacuityAudit`):
   - `gridNNEdges_allSides` and `gridNNEdges_degree_le_four` on each finite `V ⊆ ℕ × ℕ`,
   - `strictRound_inhabited` for any such `V`, including grids with interior points,
   - `strictMarkedSweep_inhabited` for `d ≥ 1, k ≤ 18`. The separate charge bound
     `strict_marked_charges` takes a sweep as input and allows `k ≤ 18 * d`,
   - `strictLayerInput_zero_inhabited` at `r = 0` and `strictLayerBoxes_zero_grid_inhabited`
     for a zero grid given the flip law and average norm bound.
2. **Full Soundness Chain** feeding directly into `FinalLayer.joint_of_patterns`,
   `FinalLayer.pair_of_joint`, `FinalLayer.WholeData`, `FinalLayer.SiteData`, and
   `FinalLayer.sampling_of_records` (proving `strict_local_pair` and `strict_sampling_of_regions`).
-/

set_option autoImplicit false

namespace Paper.FixedInterfaces

open Finset Real MeasureTheory FinalLayer

noncomputable section

/-! ## 1. Irreflexive 4-Neighbor Adjacency (`strictSide`) and Canonical Grid Edges -/

/-- Repaired 4-neighbor adjacency on `Point = ℕ × ℕ`, excluding self-loops (`x ≠ y`). -/
def strictSide (x y : Point) : Prop :=
  side x y ∧ x ≠ y

theorem strictSide_symm {x y : Point} (h : strictSide x y) : strictSide y x :=
  ⟨side_symm h.1, h.2.symm⟩

theorem strictSide_irrefl (x : Point) : ¬ strictSide x x :=
  fun h => h.2 rfl

/-- Exact arithmetic characterization of `strictSide`: Manhattan distance equals 1. -/
theorem strictSide_iff (x y : Point) :
    strictSide x y ↔
      ((x.1 + 1 = y.1 ∨ y.1 + 1 = x.1) ∧ x.2 = y.2) ∨
      (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2)) := by
  unfold strictSide side touch
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, h4⟩, haxis⟩, hne⟩
    rcases haxis with hx | hy
    · right; refine ⟨hx, ?_⟩
      have hne2 : x.2 ≠ y.2 := fun h => hne (Prod.ext hx h)
      omega
    · left; refine ⟨?_, hy⟩
      have hne1 : x.1 ≠ y.1 := fun h => hne (Prod.ext h hy)
      omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr h2⟩, fun he => ?_⟩
      have := congrArg Prod.fst he; omega
    · refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl h1⟩, fun he => ?_⟩
      have := congrArg Prod.snd he; omega

/-- Canonical undirected 4-neighbor internal edges of `V : Finset Point`,
oriented in increasing coordinate order so each edge appears at most once. -/
def gridNNEdges (V : Finset Point) : Finset Edge :=
  (V ×ˢ V).filter fun p =>
    (p.1.1 + 1 = p.2.1 ∧ p.1.2 = p.2.2) ∨ (p.1.1 = p.2.1 ∧ p.1.2 + 1 = p.2.2)

/-- Repaired `allSides`: every distinct 4-neighbor pair in `V` is covered by `E`. -/
def strictAllSides (V : Finset Point) (E : Finset Edge) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, strictSide x y → (x, y) ∈ E ∨ (y, x) ∈ E

/-- Repaired `spans`: `E` covers every `strictSide` edge of `V` and every vertex is
`strictSide`-linked to a root in `roots`. -/
def strictSpans (V : Finset Point) (E : Finset Edge) (roots : Finset Point) : Prop :=
  strictAllSides V E ∧ ∀ x ∈ V, ∃ r ∈ roots, linked strictSide V x r

theorem gridNNEdges_allSides (V : Finset Point) : strictAllSides V (gridNNEdges V) := by
  intro x hx y hy hxy
  rw [strictSide_iff] at hxy
  rcases hxy with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
  · left; exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, Or.inl ⟨h1, h2⟩⟩
  · right; exact mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, Or.inl ⟨h1, h2.symm⟩⟩
  · left; exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, Or.inr ⟨h1, h2⟩⟩
  · right; exact mem_filter.mpr ⟨mem_product.mpr ⟨hy, hx⟩, Or.inr ⟨h1.symm, h2⟩⟩

theorem gridNNEdges_proper {V : Finset Point} {p : Edge} (hp : p ∈ gridNNEdges V) :
    p.1 ≠ p.2 := by
  have h := (mem_filter.mp hp).2
  intro he
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · have := congrArg Prod.fst he; omega
  · have := congrArg Prod.snd he; omega

theorem gridNNEdges_mem_left {V : Finset Point} {p : Edge} (hp : p ∈ gridNNEdges V) :
    p.1 ∈ V := (mem_product.mp (mem_filter.mp hp).1).1

theorem gridNNEdges_mem_right {V : Finset Point} {p : Edge} (hp : p ∈ gridNNEdges V) :
    p.2 ∈ V := (mem_product.mp (mem_filter.mp hp).1).2

/-- **Key Fix for Bug #2:** Every vertex has degree `≤ 4` in `gridNNEdges V`
(even at interior vertices of any 2D grid!). -/
theorem gridNNEdges_degree_le_four (V : Finset Point) (x : Point) :
    (incident (gridNNEdges V) x).card ≤ 4 := by
  let S4 : Finset Edge :=
    { (x, (x.1 + 1, x.2)),
      (x, (x.1, x.2 + 1)),
      ((x.1 - 1, x.2), x),
      ((x.1, x.2 - 1), x) }
  have hsub : incident (gridNNEdges V) x ⊆ S4 := by
    intro p hp
    have ⟨hmem, hinc⟩ := mem_filter.mp hp
    have hor := (mem_filter.mp hmem).2
    simp only [S4, mem_insert, mem_singleton]
    rcases hinc with rfl | rfl
    · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Prod.ext rfl (Prod.ext h1.symm h2.symm)
      · right; left; exact Prod.ext rfl (Prod.ext h1.symm h2.symm)
    · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; left
        exact Prod.ext (Prod.ext (by dsimp only; omega) h2) rfl
      · right; right; right
        exact Prod.ext (Prod.ext h1 (by dsimp only; omega)) rfl
  calc (incident (gridNNEdges V) x).card ≤ S4.card := card_le_card hsub
    _ ≤ 4 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      simp

/-! ## 2. Repaired Forward Collision Chain (`strictSpans`, `StrictRound`, `StrictSchedule`) -/

theorem strict_discord_injective {V roots : Finset Point} {E : Finset Edge}
    (h : strictSpans V E roots) :
    Set.InjOn (fun S => (badEdges E S, S ∩ roots)) (↑V.powerset : Set (Finset Point)) := by
  intro A hA B hB he
  have hd : badEdges E A = badEdges E B := congrArg Prod.fst he
  have hr : A ∩ roots = B ∩ roots := congrArg Prod.snd he
  have hp : ∀ x y, (x, y) ∈ E → ((x ∈ A ↔ y ∈ A) ↔ (x ∈ B ↔ y ∈ B)) := by
    intro x y hx
    have hs : (x, y) ∈ badEdges E A ↔ (x, y) ∈ badEdges E B := by rw [hd]
    simp [badEdges, hx] at hs
    tauto
  have hc : ConstantOnEdges strictSide V (fun z => z ∈ A ↔ z ∈ B) := by
    intro x hx y hy he'
    rcases h.1 x hx y hy he' with h₁ | h₂
    · have := hp x y h₁; tauto
    · have := hp y x h₂; tauto
  ext x
  by_cases hx : x ∈ V
  · obtain ⟨r, hr', hl⟩ := h.2 _ hx
    apply (hl _ hc).mpr
    have he' : r ∈ A ∩ roots ↔ r ∈ B ∩ roots := by rw [hr]
    simpa [hr'] using he'
  · exact iff_of_false (fun h₀ => hx (mem_powerset.mp hA h₀))
      (fun h₀ => hx (mem_powerset.mp hB h₀))

theorem strict_coloring_partition {V roots : Finset Point} {E : Finset Edge}
    (h : strictSpans V E roots) (t : ℝ) :
    (∑ S ∈ V.powerset, exp (-t * (badEdges E S).card)) ≤
      exp (roots.card + (E.card : ℝ) * exp (-t)) := by
  let encode := fun S => (badEdges E S, S ∩ roots)
  let f := fun p : Finset Edge × Finset Point => exp (-t * p.1.card)
  have hs : V.powerset.image encode ⊆ E.powerset ×ˢ roots.powerset := by
    intro p hp
    obtain ⟨S, _, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _), mem_powerset.mpr inter_subset_right⟩
  have hbound := sum_le_sum_of_subset_of_nonneg (f := f) hs (fun _ _ _ => (exp_pos _).le)
  rw [sum_image (strict_discord_injective h), sum_product] at hbound
  apply hbound.trans
  have he : ∀ C : Finset Edge, (∑ R ∈ roots.powerset, f (C, R)) =
      (2 : ℝ) ^ roots.card * ∏ _e ∈ C, exp (-t) := by
    intro C; simp [f, ← exp_nat_mul, mul_comm]
  simp_rw [he]
  rw [← mul_sum, ← prod_one_add, prod_const, exp_add]
  have h₂ : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h₁ : (2 : ℝ) ^ roots.card ≤ exp (roots.card : ℝ) := by
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h₂ roots.card
  have hh : 1 + exp (-t) ≤ exp (exp (-t)) := by
    rw [add_comm]; exact add_one_le_exp _
  rw [exp_nat_mul]
  exact mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) hh _) (by positivity) (by positivity)

theorem strict_collision_step {V roots : Finset Point} {E : Finset Edge}
    (h : strictSpans V E roots) {a : Finset Point → ℝ}
    {α z t b Z : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (ha : ∀ i ∈ V.powerset, 0 ≤ a i ∧ a i ≤ 1)
    (hz : (∑ i ∈ V.powerset, a i) ≤ exp z)
    (hstep : Z ≤ exp b * ∑ i ∈ V.powerset, a i * exp (α * (-t * (badEdges E i).card))) :
    Z ≤ exp ((1 - α) * z + (b + α * (roots.card + (E.card : ℝ) * exp (-t)))) := by
  apply hstep.trans
  have hh := mass_interpolation V.powerset a _ hα hα' ha hz (strict_coloring_partition h t)
  apply (mul_le_mul_of_nonneg_left hh (exp_pos b).le).trans
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)

inductive StrictForwardStep (α B z z' : ℝ) : Prop
  | sweep {K : Type} [Fintype K] (V roots : Labels) (E : Finset Edge)
      (h : strictSpans V E roots) (a : Labels → ℝ) (ha : ∀ A ∈ V.powerset, 0 ≤ a A)
      (purity : ∀ Y ∈ V.powerset,
        (∑ A ∈ V.powerset, a A * (1 / 2 : ℝ) ^ ((A \ Y) ∪ (Y \ A)).card) ≤ 1)
      (hz : z = ∑ A ∈ V.powerset, a A)
      (g : ℕ) (edges : ℕ → Edge) (states : Labels → K → ℕ → Labels)
      (path : ∀ A ∈ V.powerset, ∀ k, Sweep E g edges (states A k))
      (start : ∀ A ∈ V.powerset, ∀ k, badEdges E (states A k 0) = badEdges E A)
      (p : Labels → K → ℝ) (hp : ∀ A ∈ V.powerset, ∀ k, 0 ≤ p A k)
      (hn : ∀ A ∈ V.powerset, ∑ k, p A k ≤ 1)
      (b t : ℝ) (scale : α * t = log (5 / 4) / 8)
      (budget : b + α * (roots.card + (E.card : ℝ) * exp (-t)) ≤ B)
      (mass : z' ≤ exp b * ∑ A ∈ V.powerset,
        a A * ∑ k, p A k * (4 / 5 : ℝ) ^ (active g edges (states A k)).card) :
      StrictForwardStep α B z z'

theorem strict_forward_step {α B z z' x : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (h : StrictForwardStep α B z z') (hx : z ≤ exp x) :
    z' ≤ exp ((1 - α) * x + B) := by
  cases h with
  | sweep V roots E hs a ha purity hz g edges states path start p hp hn b t scale budget mass =>
    have hcap := coefficient_cap V.powerset a
      (fun A Y => (1 / 2 : ℝ) ^ ((A \ Y) ∪ (Y \ A)).card)
      ha (fun _ _ _ _ => by positivity) (by intro Y _; simp) purity
    rw [hz] at hx
    apply le_trans _ (exp_le_exp.mpr (add_le_add (le_refl ((1 - α) * x)) budget))
    apply strict_collision_step hs hα hα' hcap hx
    apply mass.trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply sum_le_sum; intro A hA
    apply mul_le_mul_of_nonneg_left _ (ha _ hA)
    apply le_trans _ (mul_le_of_le_one_left (exp_pos _).le (hn A hA))
    rw [sum_mul]
    apply sum_le_sum; intro k _
    apply mul_le_mul_of_nonneg_left _ (hp _ hA k)
    have hh := sweep_penalty (path A hA k)
    rw [start A hA k, ← scale, neg_mul, ← mul_neg, mul_assoc, mul_neg t, ← neg_mul t] at hh
    exact hh

structure StrictForward (Z : ℝ) where
  α : ℝ
  B : ℝ
  initial : ℝ
  extra : ℝ
  groups : ℕ
  mass : ℕ → ℝ
  alpha_pos : 0 < α
  alpha_le : α ≤ 1
  initial_nn : 0 ≤ initial
  overhead_nn : 0 ≤ B
  first : mass 0 ≤ exp initial
  steps : ∀ j < groups, StrictForwardStep α B (mass j) (mass (j + 1))
  terminal : Z ≤ exp extra * mass groups

def strictForwardCost {Z : ℝ} (h : StrictForward Z) : ℝ :=
  h.extra + (exp (-h.α * h.groups) * h.initial + h.B / h.α)

theorem strict_forward_collision {Z : ℝ} (h : StrictForward Z) :
    Z ≤ exp (strictForwardCost h) := by
  have hs := collision_iterate h.alpha_pos h.alpha_le h.initial_nn h.overhead_nn
    h.mass h.groups h.first (fun j hj _ => strict_forward_step h.alpha_pos.le h.alpha_le (h.steps j hj))
  rw [strictForwardCost, exp_add]
  exact h.terminal.trans (mul_le_mul_of_nonneg_left hs (exp_pos _).le)

/-- Repaired `Round V` using `strictSpans` (habitable on ANY finite 2D grid!). -/
structure StrictRound (V : Labels) where
  xs : List Point
  E : Finset Edge
  roots : Labels
  g : ℕ
  e : ℕ → Edge
  span : strictSpans V E roots
  fresh : ∀ p ∈ E, p.1 ∉ xs ∧ p.2 ∉ xs
  cover : ∀ p ∈ E, ∃ t < g, e t = p
  degree : ∀ x, (incident E x).card ≤ 4

def strictExtendLaw {V : Labels} (r : StrictRound V) (μ : SwapLaw) : SwapLaw :=
  fun f => μ (grow r.xs (propagate r.e r.g f))

def strictRoundCost {V : Labels} (r : StrictRound V) (α t : ℝ) : ℝ :=
  r.xs.length * log (4 / 3) + α * (r.roots.card + (r.E.card : ℝ) * exp (-t))

theorem strict_run_round {V : Labels} (r : StrictRound V) (A : Labels) :
    ∃ S, Sweep r.E r.g r.e S ∧ badEdges r.E (S 0) = badEdges r.E A ∧
      grow r.xs (propagate r.e r.g (fun _ => 1)) A ≤
        (4 / 3 : ℝ) ^ r.xs.length * (4 / 5 : ℝ) ^ (active r.g r.e S).card := by
  obtain ⟨T, ht, hh⟩ := grow_max r.xs A (propagate r.e r.g (fun _ => 1))
  obtain ⟨S, hs, hf, hle⟩ := trajectory r.e r.g T (fun _ => 1)
  refine ⟨S, ⟨r.cover, r.degree, ?_⟩, ?_, ?_⟩
  · intro t h x hn
    have hu := hf t h x hn
    exact ⟨mem_filter.mpr ⟨mem_range.mpr h, hu.1⟩, hu.2⟩
  · rw [hs]
    apply filter_congr; intro p hp
    rw [ht p.1 (r.fresh p hp).1, ht p.2 (r.fresh p hp).2]
  · rw [mul_one] at hle
    exact hh.trans (mul_le_mul_of_nonneg_left hle (by positivity))

theorem strict_generated_step {V : Labels} {μ : SwapLaw} (h : Generated V μ)
    (r : StrictRound V) {α B t : ℝ}
    (scale : α * t = log (5 / 4) / 8) (budget : strictRoundCost r α t ≤ B) :
    StrictForwardStep α B (μ (fun _ => 1)) (strictExtendLaw r μ (fun _ => 1)) := by
  obtain ⟨a, hp, ha, hpur⟩ := generated_purity h
  choose S hs using strict_run_round r
  refine StrictForwardStep.sweep (K := Unit) V r.roots r.E r.span a hp hpur ?_ r.g r.e
    (fun A _ => S A) (fun A _ _ => (hs A).1) (fun A _ _ => (hs A).2.1)
    (fun _ _ => 1) (by intros; norm_num) (by intros; simp) _ t scale budget ?_
  · simpa only [mul_one] using ha (fun _ => 1)
  · rw [strictExtendLaw, ha, exp_nat_mul, exp_log (by norm_num), Finset.mul_sum]
    apply sum_le_sum; intro A hA
    simp only [one_mul, Fintype.sum_unique]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hs A).2.2 (hp A hA)

structure StrictSchedule (Z : ℝ) where
  α : ℝ
  B : ℝ
  t : ℝ
  initial : ℝ
  extra : ℝ
  groups : ℕ
  V : ℕ → Labels
  law : ℕ → SwapLaw
  alpha_pos : 0 < α
  alpha_le : α ≤ 1
  scale : α * t = log (5 / 4) / 8
  initial_nn : 0 ≤ initial
  overhead_nn : 0 ≤ B
  first : law 0 (fun _ => 1) ≤ exp initial
  rounds : ∀ j < groups, Generated (V j) (law j) ∧
    ∃ r : StrictRound (V j), strictRoundCost r α t ≤ B ∧ law (j + 1) = strictExtendLaw r (law j)
  terminal : Z ≤ exp extra * law groups (fun _ => 1)

def strictScheduleForward {Z : ℝ} (s : StrictSchedule Z) : StrictForward Z where
  α := s.α
  B := s.B
  initial := s.initial
  extra := s.extra
  groups := s.groups
  mass j := s.law j (fun _ => 1)
  alpha_pos := s.alpha_pos
  alpha_le := s.alpha_le
  initial_nn := s.initial_nn
  overhead_nn := s.overhead_nn
  first := s.first
  steps := by
    intro j hj
    obtain ⟨h, r, hr, hl⟩ := s.rounds j hj
    rw [hl]
    exact strict_generated_step h r s.scale hr
  terminal := s.terminal

/-! ## 3. Repaired Backward Witness Boxes (`StrictBoxes`, `StrictMarkedSweep`, `StrictRectanglePaths`) -/

theorem strict_line_same {V S : Finset Point} {a b : ℕ} (d : Bool) (i : ℕ) (hr : rectangle V)
    (ha : atLine d i a ∈ V) (hb : atLine d i b ∈ V)
    (h : ∀ x ∈ V, ∀ y ∈ V, strictSide x y → coord d x = i → coord d y = i →
      (x ∈ S ↔ y ∈ S)) :
    atLine d i a ∈ S ↔ atLine d i b ∈ S := by
  have hh : ∀ p q : ℕ, p ≤ q → atLine d i p ∈ V → atLine d i q ∈ V →
      (atLine d i p ∈ S ↔ atLine d i q ∈ S) := by
    intro p q hp hx hy
    have hs (j : ℕ) (hl : p ≤ j) (hu : j ≤ q) : atLine d i j ∈ V := by
      apply hr _ hx _ hy
      all_goals cases d <;> simp [atLine, hl, hu]
    apply interval_constant (fun j => atLine d i j ∈ S) hp
    intro j hj hj'
    apply h _ (hs j hj hj'.le) _ (hs (j + 1) (by omega) hj')
    · rw [strictSide_iff]; cases d <;> simp [atLine]
    · cases d <;> rfl
    · cases d <;> rfl
  rcases le_total a b with h₀ | h₀
  · exact hh _ _ h₀ ha hb
  · exact (hh _ _ h₀ hb ha).symm

theorem strict_side_same {V S : Finset Point} {E : Finset Edge} (h : strictAllSides V E)
    {x y : Point} (hx : x ∈ V) (hy : y ∈ V) (he : strictSide x y)
    (h₁ : ∀ e ∈ badEdges E S, e.1 ≠ x) (h₂ : ∀ e ∈ badEdges E S, e.1 ≠ y) :
    x ∈ S ↔ y ∈ S := by
  rcases h _ hx _ hy he with hh | hh
  · exact Classical.byContradiction fun hn => h₁ (x, y) (mem_filter.mpr ⟨hh, hn⟩) rfl
  · symm
    exact Classical.byContradiction fun hn => h₂ (y, x) (mem_filter.mpr ⟨hh, hn⟩) rfl

/-- Repaired `Boxes` using `island strictSide`! -/
structure StrictBoxes (V S : Finset Point) (d k : ℕ) (c : Prop) where
  indices : Finset Point
  box : Point → Finset Point
  count : k ≤ 18 * indices.card
  inside : ∀ i ∈ indices, box i ⊆ V
  shape : ∀ i ∈ indices, island strictSide (box i)
  size : ∀ i ∈ indices, ∀ b, d < ((box i).image (coord b)).card
  apart : ∀ i ∈ indices, ∀ j ∈ indices, ∀ x ∈ box i, x ∈ box j → i = j
  witness : ∀ i ∈ indices, i ∈ box i ∧ (i ∈ S ↔ c)

theorem strict_clean_line {V S : Finset Point} {E : Finset Edge} {d k : ℕ} {c : Prop}
    (hr : rectangle V) (h : strictAllSides V E)
    (L : StrictBoxes V S d k c) (b : Bool) (hu : (badEdges E S).card < d)
    (hk : 18 * (badEdges E S).card < k) :
    ∃ x ∈ V, ∀ y ∈ V, coord b y = coord b x → (y ∈ S ↔ c) := by
  classical
  let U := badEdges E S
  have ex : ∃ i ∈ L.indices, ∀ e ∈ U, e.1 ∉ L.box i := by
    by_contra! hn
    choose! e he hm using hn
    have hi : Set.InjOn e (↑L.indices : Set Point) := by
      intro i hi j hj hij
      exact L.apart i hi j hj _ (hm i hi) (by rw [hij]; exact hm j hj)
    have h₁ := card_le_card_of_injOn e (show Set.MapsTo e (↑L.indices) (↑U) from he) hi
    change L.indices.card ≤ (badEdges E S).card at h₁
    have := L.count
    omega
  obtain ⟨i, hi, hh⟩ := ex
  have hcc : ConstantOnEdges strictSide (L.box i) (fun x => x ∈ S) := by
    intro x hx y hy he
    exact strict_side_same h (L.inside i hi hx) (L.inside i hi hy) he
      (fun e he eq => hh e he (eq.symm ▸ hx)) (fun e he eq => hh e he (eq.symm ▸ hy))
  let r := fun e : Edge => coord b e.1
  have hn : ¬ (L.box i).image (coord b) ⊆ U.image r := fun hsub =>
    (not_lt_of_ge ((card_le_card hsub).trans card_image_le)) (hu.trans (L.size i hi b))
  obtain ⟨u, hu', hr'⟩ := not_subset.mp hn
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu'
  have hxv := L.inside i hi hx
  have hc := ((L.shape i hi).2 x hx i (L.witness i hi).1 _ hcc).trans (L.witness i hi).2
  refine ⟨x, hxv, ?_⟩
  intro y hy he
  have eq (z : Point) (hz : coord b z = coord b x) :
      atLine b (coord b x) (coord (!b) z) = z := by rw [← hz]; cases b <;> rfl
  have ha := eq y he
  have hb := eq x rfl
  apply Iff.trans _ hc
  have hl := strict_line_same (S := S) (a := coord (!b) y) (b := coord (!b) x) b (coord b x) hr
    (by rw [ha]; exact hy) (by rw [hb]; exact hxv) (by
      intro v hv w hw hvw hv' hw'
      apply strict_side_same h hv hw hvw
      · intro e he' h₀
        exact hr' (mem_image.mpr ⟨e, he', by unfold r; rw [h₀, hv']⟩)
      · intro e he' h₀
        exact hr' (mem_image.mpr ⟨e, he', by unfold r; rw [h₀, hw']⟩))
  rwa [ha, hb] at hl

theorem strict_many_bad_edges {V S : Finset Point} {E : Finset Edge} {d k : ℕ}
    (hr : rectangle V) (hc : crossClosed V) (h : strictAllSides V E)
    (black : StrictBoxes V S d k True) (white : StrictBoxes V S d k False) (hk : k ≤ 18 * d) :
    k ≤ 18 * (badEdges E S).card := by
  by_contra! hn
  have hu : (badEdges E S).card < d := by omega
  obtain ⟨x, hx, h₁⟩ := strict_clean_line hr h black true hu hn
  obtain ⟨y, hy, h₂⟩ := strict_clean_line hr h white false hu hn
  have hv := hc x hx y hy
  exact (h₂ _ hv rfl).mp ((h₁ _ hv rfl).mpr trivial)

/-- Repaired `MarkedSweep d k` using `strictAllSides` and `StrictBoxes` (habitable!). -/
structure StrictMarkedSweep (d k : ℕ) where
  V : Labels
  E : Finset Edge
  g : ℕ
  edge : ℕ → Edge
  state : ℕ → Labels
  rect : rectangle V
  closed : crossClosed V
  all : strictAllSides V E
  sweep : Sweep E g edge state
  black : StrictBoxes V (state 0) d k True
  white : StrictBoxes V (state 0) d k False

def strictUpdates {d k : ℕ} (s : StrictMarkedSweep d k) : ℕ :=
  (active s.g s.edge s.state).card

theorem strict_marked_charges {d k : ℕ} (hk : k ≤ 18 * d) (s : StrictMarkedSweep d k) :
    k ≤ 144 * strictUpdates s := by
  have h₁ := strict_many_bad_edges s.rect s.closed s.all s.black s.white hk
  have h₂ := charge s.sweep
  unfold strictUpdates
  omega

theorem strict_history_decay {d k : ℕ} (hk : k ≤ 18 * d) (n : ℕ)
    (path : Fin n → StrictMarkedSweep d k) :
    (4 / 5 : ℝ) ^ (∑ j, strictUpdates (path j)) ≤ exp (-swapPenalty n k) := by
  have hs := sum_le_sum (s := univ) (fun j _ => strict_marked_charges hk (path j))
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at hs
  have hh : (n : ℝ) * k ≤ 144 * ((∑ j, strictUpdates (path j) : ℕ) : ℝ) := by exact_mod_cast hs
  have he : (4 / 5 : ℝ) = exp (-log (5 / 4)) := by
    rw [exp_neg, exp_log (by norm_num)]; norm_num
  rw [he, ← exp_nat_mul, exp_le_exp, swapPenalty]
  linarith [mul_le_mul_of_nonneg_left hh (log_nonneg (by norm_num : (1 : ℝ) ≤ 5 / 4))]

structure StrictRectanglePaths (Z M : ℝ) where
  d : ℕ
  k : ℕ
  n : ℕ
  size : k ≤ 18 * d
  count : ℕ
  path : Fin count → Fin n → StrictMarkedSweep d k
  w : Fin count → ℝ
  pos : ∀ a, 0 ≤ w a
  norm : ∑ a, w a ≤ Z
  branch : M ≤ ∑ a, w a * (4 / 5 : ℝ) ^ (∑ j, strictUpdates (path a j))

theorem strict_backward_mass {Z M : ℝ} (h : StrictForward Z) (p : StrictRectanglePaths Z M) :
    M ≤ exp (strictForwardCost h - swapPenalty p.n p.k) := by
  rw [sub_eq_add_neg, exp_add]
  apply p.branch.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (p.norm.trans (strict_forward_collision h))
    (exp_pos _).le)
  rw [sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (strict_history_decay p.size p.n (p.path a)) (p.pos a)

structure StrictRectangleData (M loss : ℝ) where
  Z : ℝ
  z : ℝ
  idle : ℕ
  h : StrictForward Z
  p : StrictRectanglePaths Z z
  marked : M ≤ (2 : ℝ) ^ idle * z
  depth : (idle : ℝ) * log 2 + strictForwardCost h + 2 * loss ≤ swapPenalty p.n p.k

theorem strict_rectangle_decay {M loss : ℝ} (h : StrictRectangleData M loss) :
    M ≤ exp (-2 * loss) := by
  apply h.marked.trans
  apply (mul_le_mul_of_nonneg_left (strict_backward_mass h.h h.p) (by positivity)).trans
  rw [show (2 : ℝ) ^ h.idle = exp (h.idle * log 2) by rw [exp_nat_mul, exp_log (by norm_num)],
    ← exp_add, exp_le_exp]
  linarith [h.depth]

structure StrictBoxSchedule (idle : ℕ) (mass loss : ℝ) where
  Z : ℝ
  forward : StrictSchedule Z
  backward : StrictRectanglePaths Z mass
  depth : (idle : ℝ) * log 2 + strictForwardCost (strictScheduleForward forward) + 2 * loss ≤
    swapPenalty backward.n backward.k

def strict_scheduled_box {idle : ℕ} {mass loss : ℝ} (h : StrictBoxSchedule idle mass loss) :
    StrictRectangleData ((2 : ℝ) ^ idle * mass) loss where
  Z := h.Z
  z := mass
  idle := idle
  h := strictScheduleForward h.forward
  p := h.backward
  marked := le_rfl
  depth := h.depth

/-! ## 4. Repaired `StrictLayerInput`, `StrictLayerEndpoint`, `StrictLayerBoxes`, & Full Chain -/

inductive StrictProjectedMoment (r : ℕ) (loss : ℝ) : ℝ → Prop
  | zero (hr : r = 0) {y : ℝ} (hy : y ≤ 1) : StrictProjectedMoment r loss y
  | expansion {D P H : Type} [Fintype D] [Fintype P] [Fintype H]
      (c v : D → P → ℝ) (w : H → ℝ) (Q : H → P → ℝ) (R : Finset H)
      (hc : ∀ d p, 0 ≤ c d p) (hv : ∀ d p, 0 ≤ v d p) (hw : ∀ h, 0 ≤ w h)
      (hq : ∀ h p, 0 ≤ Q h p)
      (dom : ∀ d p, c d p ≤ ∑ h, w h * Q h p)
      (support : ∀ d p, 0 < c d p → ∀ h, 0 < Q h p → h ∈ R)
      (swap : ∀ d, ∀ h ∈ R, ∑ p, Q h p * v d p ≤ 1)
      (M : Fin r → ℝ) (hm : ∀ i, 0 ≤ M i) (data : ∀ i, StrictRectangleData (M i) loss)
      (factor : (Fintype.card D : ℝ) * (∑ h ∈ R, w h) ≤ ∏ i, M i) :
      StrictProjectedMoment r loss (∑ d, ∑ p, c d p * v d p)

theorem strict_projected_decay {r : ℕ} {loss X : ℝ} (h : StrictProjectedMoment r loss X) :
    X ≤ exp (-2 * loss * r) := by
  cases h with
  | zero hr hy =>
    subst hr; simpa using hy
  | expansion c v w Q R hc hv hw hq dom support swap M hm data factor =>
    have h₀ := sum_le_sum (s := univ) (fun d _ =>
      marked_comparison (c d) (v d) w Q R (hc d) (hv d) hw hq (dom d) (support d) (swap d))
    rw [sum_const, card_univ, nsmul_eq_mul] at h₀
    apply (h₀.trans factor).trans
    have h₁ := prod_le_prod (s := univ) (fun i _ => hm i)
      (fun i _ => strict_rectangle_decay (data i))
    rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul, mul_comm (r : ℝ)] at h₁
    exact h₁

theorem strict_projected_from_layers {r : ℕ} {H : Fin r → Type} [∀ i, Fintype (H i)]
    {V D : Type} [DecidableEq V] [Fintype V] [Fintype D] {loss : ℝ}
    (E : ℕ → Matching V) (t : ℕ) (c : D → Word V → ℝ) (b : Word V → ℝ)
    (evalPauli : D → Word V → ℝ) (w : ∀ i, H i → ℝ)
    (sites : (∀ i, H i) → Finset V) (marks : Fin r → Set (Set V))
    (allowed : ∀ i, Finset (H i)) (hc : ∀ d p, 0 ≤ c d p)
    (hb : ∀ d p, c d p ≤ b p) (hw : ∀ i h, 0 ≤ w i h)
    (occupied : ∀ d p, 0 < c d p → ∀ i, ∀ A ∈ marks i, ∃ x ∈ A, p x ≠ 0)
    (mark : ∀ h i, (∀ A ∈ marks i, ∃ x ∈ cone E A t, x ∈ sites h) → h i ∈ allowed i)
    (expand : ∀ q, evolve E b t q =
      ∑ h : (∀ i, H i), (∏ i, w i (h i)) * swapCoeff (sites h) q)
    (swap : ∀ d h, ∑ q, swapCoeff (sites h) q * (evalPauli d q) ^ 2 ≤ 1)
    (idle : Fin r → ℕ) (count : (Fintype.card D : ℝ) ≤ ∏ i, (2 : ℝ) ^ (idle i))
    (M : Fin r → ℝ) (data : ∀ i, StrictRectangleData (M i) loss)
    (mass : ∀ i, (2 : ℝ) ^ (idle i) * (∑ h ∈ allowed i, w i h) ≤ M i) :
    StrictProjectedMoment r loss
      (∑ d, ∑ q, evolve E (c d) t q * (evalPauli d q) ^ 2) := by
  classical
  have hm (i : Fin r) : 0 ≤ ∑ h ∈ allowed i, w i h :=
    sum_nonneg fun h _ => hw i h
  refine StrictProjectedMoment.expansion (fun d => evolve E (c d) t)
    (fun d q => (evalPauli d q) ^ 2) (fun h => ∏ i, w i (h i))
    (fun h => swapCoeff (sites h)) (goodChoices allowed)
    (fun d => evolve_nonneg E (hc d) t) (fun _ _ => sq_nonneg _)
    (fun h => prod_nonneg (fun i _ => hw _ _)) ?_ ?_ ?_ (fun d h _ => swap d h)
    M (fun i => (mul_nonneg (by positivity) (hm i)).trans (mass i)) data ?_
  · intro h q
    dsimp only [swapCoeff]
    split <;> positivity
  · intro d q
    exact (evolve_mono E (hb d) t q).trans (expand q).le
  · intro d q hq h hs
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun i => mark h i ?_⟩
    intro A hA
    exact hit_from_coeff E (c d) A (fun p hp => occupied d p hp i A hA) t q hq (sites h) hs
  · rw [choices_product]
    apply (mul_le_mul_of_nonneg_right count (prod_nonneg (fun i _ => hm i))).trans
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun i _ => mul_nonneg (by positivity) (hm i)) (fun i _ => mass i)

/-- Repaired `LayerInput`: handles `r = 0` via `empty` (fixing Bug #1) and uses
`StrictBoxSchedule` (fixing Bug #2)! -/
inductive StrictLayerInput (r : ℕ) (loss : ℝ) : ℝ → Prop
  | empty (hr : r = 0) {y : ℝ} (hy : y ≤ 1) : StrictLayerInput r loss y
  | run {V A Ξ D : Type} [DecidableEq V] [Fintype V] [Fintype A] [Fintype D]
      [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
      (ψ : Ξ → Config V → A → ℂ) (hn : ∀ u, ∑ x, ∑ a, ‖ψ u x a‖ ^ 2 = 1)
      (z : D → A → ℝ) (hz : ∀ d a, |z d a| ≤ 1)
      (hi : ∀ d p, Integrable (measuredSquare ψ (z d) p) μ₀)
      (tag : V → Fin r) (U : Finset V) (e : ℕ → V × V) (t : ℕ)
      (proper : ∀ j < t, (e j).1 ≠ (e j).2)
      (inside : ∀ j < t, tag (e j).1 = tag (e j).2)
      (marks : Fin r → Set (Set V)) (hm : ∀ i, ∀ A ∈ marks i, ∀ x ∈ A, tag x = i)
      (family : D → Finset (Finset V)) (f : D → ℕ → Word V → ℝ)
      (passes : ∀ d j, j < t → HaarPass {e j} (f d j) (f d (j + 1)))
      (endValue : ∀ d p, f d t p = ∫ u, measuredSquare ψ (z d) p u ∂μ₀)
      (idle : Fin r → ℕ) (count : (Fintype.card D : ℝ) ≤ ∏ i, (2 : ℝ) ^ (idle i))
      (data : ∀ i, StrictBoxSchedule (idle i)
        (∑ h ∈ permitted tag (fun j => {e j}) t marks i, localWeight tag U e t i h) loss) :
      StrictLayerInput r loss (∑ d, ∑ p, selected U marks (family d) p * f d 0 p)

theorem strict_layer_moment {r : ℕ} {loss y : ℝ} (h : StrictLayerInput r loss y) :
    StrictProjectedMoment r loss y := by
  cases h with
  | empty hr hy => exact StrictProjectedMoment.zero hr hy
  | run μ₀ ψ hn z hz hi tag U e t proper inside marks hm family f passes endValue idle count data =>
    let E := fun j => ({e j} : Matching _)
    let c := fun d => selected U marks (family d)
    have edges : ∀ j < t, (e j).1 ≠ (e j).2 ∧ E j = {e j} :=
      fun j hj => ⟨proper j hj, rfl⟩
    have internal : ∀ j < t, ∀ a ∈ E j, tag a.1 = tag a.2 := by
      intro j hj a ha
      rw [mem_singleton.mp ha]
      exact inside j hj
    have hsq (d p) :
        Real.sqrt (∫ u, measuredSquare ψ (z d) p u ∂μ₀) ^ 2 =
          ∫ u, measuredSquare ψ (z d) p u ∂μ₀ :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hr := strict_projected_from_layers E t c (relaxed U)
      (fun d q => Real.sqrt (∫ u, measuredSquare ψ (z d) q u ∂μ₀))
      (localWeight tag U e t) (assemble tag) marks (permitted tag E t marks)
      (fun d p => (selected_bound U marks (family d) p).1)
      (fun d p => (selected_bound U marks (family d) p).2)
      (local_nonneg tag U e t) (fun d => selected_hits U marks (family d))
      (permitted_of_hits tag E t internal marks hm)
      (separated_expansion tag U e E t edges inside)
      (fun d h => by
        simp only [hsq]
        exact integrated_swap ψ hn (z d) (hz d) (hi d) (assemble tag h))
      idle count _ (fun i => strict_scheduled_box (data i)) (fun _ => le_rfl)
    have hsum (d) := sweep_transport E t (selected U marks (family d)) (f d) (passes d)
    simp_rw [hsum, endValue]
    simpa only [hsq] using hr

/-- Repaired `LocalProjection` using `StrictProjectedMoment` (handles `r = 0` cleanly!). -/
inductive StrictLocalProjection {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (g : Ω → ℝ) (C r : ℕ) (loss : ℝ) : Prop
  | trivial (hr : r = 0) (hi : Integrable g ν) (hbound : (∫ u, |g u| ∂ν) ≤ 4 * 2 ^ C) :
      StrictLocalProjection ν g C r loss
  | records {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
      (f : A → ℝ) (hi : Integrable g ν) (hf : Integrable f μ)
      (hs : Integrable (fun x => f x ^ 2) μ)
      (restrict : (∫ u, |g u| ∂ν) ≤ 4 * 2 ^ C * ∫ x, |f x| ∂μ)
      (moment : StrictProjectedMoment r loss (∫ x, f x ^ 2 ∂μ)) :
      StrictLocalProjection ν g C r loss

theorem strict_endpoint_from_rectangles {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {g : Ω → ℝ} {C r : ℕ} {loss : ℝ} (h : StrictLocalProjection ν g C r loss) :
    EndBound ν g (C - loss * r) := by
  have h₃ : (2 : ℝ) ^ C ≤ exp C := by
    have hh : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) hh C
  cases h with
  | trivial hr hi hbound =>
    subst hr
    refine ⟨hi, hbound.trans ?_⟩
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left h₃ (by norm_num)
  | records μ f hi hf hs hr hM =>
    have h₁ := (first_from_second hf hs).trans (strict_projected_decay hM)
    have h₂ : (∫ x, |f x| ∂μ) ≤ exp (-(loss * r)) := by
      apply le_of_sq_le_sq _ (exp_pos _).le
      rw [sq (exp _), ← exp_add, show -(loss * r) + -(loss * r) = -2 * loss * r by ring]
      exact h₁
    refine ⟨hi, hr.trans ?_⟩
    rw [sub_eq_add_neg, exp_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num)) h₂
      (integral_nonneg fun _ => abs_nonneg _) (by positivity)

/-- Repaired `LayerEndpoint` fixing Bug #1: includes the `r = 0` norm-1 branch (SM line 330:
"For `W = ∅`, Eq. (S26) with no constraints suffices") and uses `StrictLayerInput'`. -/
inductive StrictLayerEndpoint {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (g : Ω → ℝ) (C r : ℕ) (loss : ℝ) : Prop
  | unconditioned {I : Type} [DecidableEq I] [Fintype I]
      {m : Ω → Finset I → ℝ} {i j : I}
      (hr : r = 0)
      (h : FlipLaw ν m)
      (xs : List (Finset I × Bool)) (hx : xs.length ≤ C)
      (hi : Integrable g ν) (hg : corner (cellTests m xs) i j g)
      (hnorm : avgNorm ν m ≤ 1) :
      StrictLayerEndpoint ν g C r loss
  | records {I U J : Type} [MeasurableSpace U]
      [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {μ : Measure U} [IsProbabilityMeasure μ]
      {m : Ω → Finset I → ℝ} {b : U → Finset J → ℝ}
      {i j : I}
      (h : FlipLaw ν m) (hc : FlipLaw μ b)
      (xs : List (Finset I × Bool)) (hx : xs.length ≤ C)
      (hi : Integrable g ν) (hg : corner (cellTests m xs) i j g)
      (disintegrate : avgNorm ν m = avgNorm μ b)
      (layers : StrictLayerInput r loss (∑ S, ∫ u, (b u S) ^ 2 ∂μ)) :
      StrictLayerEndpoint ν g C r loss

theorem strict_endpoint_record {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {g : Ω → ℝ} {C r : ℕ} {loss : ℝ}
    (H : StrictLayerEndpoint ν g C r loss) : StrictLocalProjection ν g C r loss := by
  cases H with
  | @unconditioned _ _ _ m _ _ hr h xs hx hi hg hnorm =>
    obtain ⟨ht, hle⟩ := cell_bound h xs
    refine StrictLocalProjection.trivial hr hi ?_
    apply (corner_norm ht hi hg).trans
    have hpow : (2 : ℝ) ^ xs.length * avgNorm ν m ≤ (2 : ℝ) ^ C := by
      calc (2 : ℝ) ^ xs.length * avgNorm ν m
          ≤ (2 : ℝ) ^ C * 1 :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hx) hnorm
              (integral_nonneg fun _ => abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ C := mul_one _
    exact mul_le_mul_of_nonneg_left (hle.trans hpow) (by norm_num)
  | @records _ _ _ _ _ _ _ _ μ _ m b _ _ h hc xs hx hi hg hd layers =>
    obtain ⟨ht, hle⟩ := cell_bound h xs
    refine StrictLocalProjection.records μ (series b) hi (stat_int (flip_stat hc))
      (stat_int (series_sq_stat hc)) ?_ ?_
    · apply (corner_norm ht hi hg).trans
      rw [hd] at hle
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hle.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hx) (integral_nonneg fun _ => abs_nonneg _))
    · rw [flip_parseval hc]
      exact strict_layer_moment layers

def StrictLayerPattern {Ω I X : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [DecidableEq X]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (m : Ω → Finset I → ℝ) (i j : I)
    (F : Finset I → Finset X) (t : Finset X × Finset X) (W : Labels) (L : ℕ) (loss : ℝ) : Prop :=
  ∃ A : Labels, ∀ T ⊆ W, separated 5 T →
    StrictLayerEndpoint ν (value m F t.1 (fun _ => 1)) (L * W.card) (T ∩ A).card loss ∧
    StrictLayerEndpoint ν (value m F t.1 (walshSign j)) (L * W.card) (T ∩ A).card loss ∧
    StrictLayerEndpoint ν (value m F t.2 (walshSign i)) (L * W.card) (T \ A).card loss ∧
    StrictLayerEndpoint ν (value m F t.2 (fun S => walshSign i S * walshSign j S))
      (L * W.card) (T \ A).card loss

/-- Repaired `LayerBoxes`: identical mathematical content, with both vacuity bugs fixed! -/
structure StrictLayerBoxes {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (m : Ω → Finset I → ℝ) (i j : I)
    (N : ℕ) (B : Finset I → Labels) (X : Type) [DecidableEq X] where
  limit : ℕ
  loss : ℝ
  scale : 50 * (3 * (limit : ℝ) + 49) ≤ loss
  inside : ∀ A, B A ⊆ grid N
  localize : ∀ W ⊆ grid N,
    ∃ (F : Finset I → Finset X) (U : Finset X) (J : Finset X → Prop),
      U.card ≤ limit * W.card ∧ (∀ A, F A ⊆ U) ∧
      (∀ A C, W ⊆ B (A ∪ C) ↔ J (F A ∪ F C)) ∧
      ∀ A ⊆ U, ∀ C ⊆ U, J (A ∪ C) → StrictLayerPattern ν m i j F (A, C) W limit loss

theorem strict_assigned_rectangles {Ω I X : Type} [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] [DecidableEq X] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {m : Ω → Finset I → ℝ} {i j : I}
    {F : Finset I → Finset X} {t : Finset X × Finset X} {W : Labels} {L : ℕ} {loss : ℝ}
    (h : StrictLayerPattern ν m i j F t W L loss) : Assigned ν m i j F t W.card L loss := by
  obtain ⟨A, ha⟩ := h
  apply assign_two_copies W A
  intro T ht hs
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ha T ht hs
  rw [← Nat.cast_mul]
  exact ⟨strict_endpoint_from_rectangles (strict_endpoint_record h₁),
    strict_endpoint_from_rectangles (strict_endpoint_record h₂),
    strict_endpoint_from_rectangles (strict_endpoint_record h₃),
    strict_endpoint_from_rectangles (strict_endpoint_record h₄)⟩

theorem strict_joint_of_boxes {Ω I X : Type} [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] [DecidableEq X] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {m : Ω → Finset I → ℝ} {i j : I} {N : ℕ} {B : Finset I → Labels}
    (h : StrictLayerBoxes ν m i j N B X) (hm : ∀ S, Statistic (fun u => m u S)) :
    Joint ν m i j (grid N) B (exp (-49)) := by
  apply joint_of_patterns (X := X) _ h.scale h.inside (cost_integrable hm i j)
  intro W hw
  obtain ⟨F, U, J, hc, hu, hj, hh⟩ := h.localize W hw
  exact ⟨F, U, J, hc, hu, hj, fun A ha C hc' hj' =>
    strict_assigned_rectangles (hh A ha C hc' hj')⟩

theorem strict_local_pair {Ω I X : Type} [MeasurableSpace Ω] [Fintype I]
    [DecidableEq I] [DecidableEq X] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {N R : ℕ} {B : Finset I → Labels} {block : I → Point} {P : Labels} {i j : I}
    (L : BlockLayout block N R P B i j)
    (p : Ω → (I → Bool) → ℝ) (z : Ω → I → Bool)
    (hp : ∀ u y, 0 ≤ p u y)
    (hmi : Integrable (cellEntries p z i j mass) ν)
    (hn : (∫ u, cellEntries p z i j mass u ∂ν) = 1)
    (hf : ∀ u, LocalMoments block (walsh (p u)))
    (hm : ∀ S, Statistic (fun u => signedWalsh (p u) (z u) S))
    (h : StrictLayerBoxes ν (fun u => signedWalsh (p u) (z u)) i j N B X) :
    pairMean ν p z i j ≤ 16 * exp 1 * ((N : ℝ) ^ 2 * exp (-(1 : ℝ) * R) + exp (-(1 : ℝ) * P.card)) := by
  have he : ∀ u y, 0 ≤ entry (p u) y := fun u y =>
    div_nonneg (mul_nonneg (by positivity) (hp u y)) (by norm_num)
  have hu : pairMean ν p z i j ≤ 1 := by
    apply le_trans _ hn.le
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall ?_) hmi (Filter.Eventually.of_forall ?_)
    · intro u; dsimp only
      apply mul_nonneg _ (abs_nonneg _)
      unfold cellEntries mass
      exact add_nonneg (add_nonneg (add_nonneg (he _ _) (he _ _)) (he _ _)) (he _ _)
    · intro u; dsimp only [cellEntries]
      exact weighted_le (he u _) (he u _) (he u _) (he u _)
  apply pair_of_joint L (fun u => signed_local (hf u) (z u)) (exp_pos _).le le_rfl
    (strict_joint_of_boxes h hm) (hw := fun u => four_values (p u) (z u) i j)
    (hp := fun u => ⟨he u _, he u _, he u _, he u _⟩) hu
  unfold pairMean cellEntries
  simp_rw [weighted_cov]

/-- Repaired `PairRecords`, `RegionalHistory`, `RegionalSite`, and `sampling_of_regions`. -/
inductive StrictPairRecords (N R s : ℕ) : ℝ → Prop
  | region {Ω I : Type} [MeasurableSpace Ω] [DecidableEq I] [Fintype I]
      {ν : Measure Ω} [IsProbabilityMeasure ν] {i j : I}
      {B : Finset I → Labels} {X : Type} [DecidableEq X]
      {block : I → Point} {P : Labels} (L : BlockLayout block N R P B i j)
      (p : Ω → (I → Bool) → ℝ) (z : Ω → I → Bool)
      (hp : ∀ u y, 0 ≤ p u y)
      (hmi : Integrable (cellEntries p z i j mass) ν)
      (hn : (∫ u, cellEntries p z i j mass u ∂ν) = 1)
      (hf : ∀ u, LocalMoments block (walsh (p u)))
      (hm : ∀ S, Statistic (fun u => signedWalsh (p u) (z u) S))
      (h : StrictLayerBoxes ν (fun u => signedWalsh (p u) (z u)) i j N B X) (size : P.card = s) :
      StrictPairRecords N R s (pairMean ν p z i j)
  | edge {y : ℝ} (hy : y ≤ 1) (zero : (R = 0 ∧ 1 ≤ N) ∨ s = 0) :
      StrictPairRecords N R s y
  | mix {K : Type} [Fintype K] (p d : K → ℝ) (hp : ∀ k, 0 ≤ p k)
      (norm : ∑ k, p k ≤ 1) (h : ∀ k, StrictPairRecords N R s (d k))
      {y : ℝ} (hy : y ≤ ∑ k, p k * d k) : StrictPairRecords N R s y

theorem strict_bound_pair {N R s : ℕ} {y : ℝ} (data : StrictPairRecords N R s y) :
    y ≤ 16 * exp 1 * ((N : ℝ) ^ 2 * exp (-(1 : ℝ) * R) + exp (-(1 : ℝ) * s)) := by
  induction data with
  | region L p z hp hi hn hf hm h hs =>
    rw [← hs]
    exact strict_local_pair L p z hp hi hn hf hm h
  | edge hy zero =>
    apply hy.trans
    apply one_le_mul_of_one_le_of_one_le
    · linarith [add_one_le_exp 1]
    rcases zero with ⟨rfl, hN⟩ | rfl
    · simp only [Nat.cast_zero, mul_zero, exp_zero, mul_one]
      exact (one_le_pow₀ (show (1 : ℝ) ≤ N by exact_mod_cast hN)).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    · simp only [Nat.cast_zero, mul_zero, exp_zero]
      exact le_add_of_nonneg_left (by positivity)
  | mix p d hp hn _ hy ih =>
    apply hy.trans
    apply (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (ih k) (hp k))).trans
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) hn

inductive StrictRegionalHistory (n N w s : ℕ) (L : ℝ) : ℝ → Prop
  | history {U Ω T : Type} [MeasurableSpace U] [Fintype Ω] (ν : Measure U)
      (p X : U → Ω → ℝ) (F : ℕ → Ω → T)
      (M Y C : U → ℕ → Ω → ℝ) (m : ℕ) (R : ℕ → ℕ)
      (hm : m ≤ n) (hr : ∀ j < m, (w : ℝ) / L - 1 ≤ R j)
      (H : ∀ u, History (p u) (X u) F (M u) (Y u) (C u) m)
      (hint : Integrable (fun u => ∑ x, p u x * |M u m x - M u 0 x|) ν)
      (hcov : ∀ j < m, Integrable (fun u => ∑ x, p u x * |C u j x|) ν)
      (pair : ∀ j < m, StrictPairRecords N (R j) s (∫ u, ∑ x, p u x * |C u j x| ∂ν)) :
      StrictRegionalHistory n N w s L (∫ u, ∑ x, p u x * |M u m x - M u 0 x| ∂ν)
  | mix {K : Type} [Fintype K] (p d : K → ℝ) (hp : ∀ k, 0 ≤ p k)
      (hp' : ∑ k, p k ≤ 1) (data : ∀ k, StrictRegionalHistory n N w s L (d k))
      {y : ℝ} (hy : y ≤ ∑ k, p k * d k) : StrictRegionalHistory n N w s L y

theorem strict_regional_whole {n N w s : ℕ} {L y : ℝ}
    (data : StrictRegionalHistory n N w s L y) :
    WholeData n N w s (16 * exp 1) 1 L y := by
  induction data with
  | history ν p X F M Y C m R hm hr hist hint hcov pair =>
    exact WholeData.history ν p X F M Y C m R hm hr hist hint hcov
      (fun j hj => strict_bound_pair (pair j hj))
  | mix p d hp hn _ hy ih => exact WholeData.mix p d hp hn ih hy

def StrictRegionalSite (L γ : ℝ) (M n N w h : ℕ) (Δ : ℝ) : Prop :=
  StrictRegionalHistory n N w h L Δ ∨
    ∃ F : ℕ → ℕ → ℕ → ℝ,
      (∀ k ≤ h, ∀ s ≤ min k w, StrictRegionalHistory n N w s L (F k 0 s)) ∧
      (∀ k ≤ h, ∀ j s, j + 1 + s ≤ min k w →
        SingleData M (F k (j + 1) s) (F k j s) (F k j (s + 1))) ∧
      Δ ≤ trials (1 - (1 - γ) ^ N) h (fun k => F k (min k w) 0)

theorem strict_regional_site {L γ Δ : ℝ} {M n N w h : ℕ}
    (data : StrictRegionalSite L γ M n N w h Δ) :
    SiteData (16 * exp 1) 1 L γ M n N w h Δ := by
  rcases data with full | ⟨F, hw, hs, hΔ⟩
  · exact Or.inl (strict_regional_whole full)
  · exact Or.inr ⟨F, fun k hk s hsk => strict_regional_whole (hw k hk s hsk), hs, hΔ⟩

theorem strict_sampling_of_regions {L ρ D : ℝ} {M : ℕ} (hM : 0 < M)
    (hL : 0 < L) (hr : 0 < ρ) (hD : 0 < D) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (n N w h : ℕ) (γ : ℝ) (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω)
        [IsProbabilityMeasure ν] (S Y : Type*) [Fintype S] [Fintype Y]
        (X : S → Type*) [∀ s, Fintype (X s)]
        (μ : S → ℝ) (P : Ω → ∀ s, ℕ → X s → ℝ) (e : ℕ → Ω → S → ℝ)
        (fill : ∀ s, X s → Y → ℝ),
      1 ≤ (n : ℝ) → (N : ℝ) ^ 2 ≤ n → 0 ≤ γ → γ ≤ 1 → (w : ℝ) ≤ D * N → (n : ℝ) ≤ D * N ^ 2 → ρ * N ≤ h →
      (∀ s, 0 ≤ μ s) → (∀ s, Stochastic (fill s)) →
      (∀ u s, ∀ i < n, PrefixChange (P u s i) (P u s (i + 1)) (e i u s)) →
      let step := fun i u => ∑ s, μ s * e i u s
      let kept := fun u => ∑ s, μ s * tv (P u s 0) (P u s n)
      let out := fun u j => push μ (fun s => push (P u s j) (fill s))
      let noisy := fun u => tv (out u 0) (out u n)
      Integrable kept ν → Integrable noisy ν → (∀ i < n, Integrable (step i) ν) →
      (∀ i < n, StrictRegionalSite L γ M n N w h (∫ u, step i u ∂ν)) →
      let err := ∫ u, kept u ∂ν
      (∫ u, noisy u ∂ν) ≤ err ∧
      err ≤ (3 * (16 * exp 1 * exp 1) / 2) * (n : ℝ) ^ 3 * (exp (-c * w) + exp (-c * (n * γ))) ∧
      ∀ ε : ℝ, 2 ≤ (n : ℝ) → 0 < ε → ε ≤ 1 → K * log (n / ε) ≤ w →
        K * log (n / ε) ≤ n * γ → err ≤ ε / 2 := by
  obtain ⟨c, K, hc, hK, H⟩ := sampling_of_records hM (by norm_num : (0 : ℝ) < 1) hL hr hD
    (by positivity : (0 : ℝ) < 16 * exp 1)
  refine ⟨c, K, hc, hK, ?_⟩
  intro n N w h γ Ω _ ν _ S Y _ _ X _ μ P e fill hn hN h0 h1 hw hgrid hh hμ hfill hP
  intro step kept out noisy hkept hnoisy hstep hdata
  exact H n N w h γ Ω ν S Y X μ P e fill hn hN h0 h1 hw hgrid hh hμ hfill hP
    hkept hnoisy hstep (fun i hi => strict_regional_site (hdata i hi))

/-! ## 5. Machine-Checked Non-Vacuity / Inhabitability Certificates!

Directly contrasting `Paper.VacuityAudit` (`layerBoxes_false`, `round_with_interior_false`,
`markedSweep_false`), we prove every single repaired interface is genuinely inhabited
on concrete 2D grids with interior points and at `r = 0` / `W = ∅`! -/

/-- Contrast with `Paper.VacuityAudit.round_with_interior_false`: `StrictRound V` is
inhabited for EVERY finite `V : Labels`, including `grid 3` which contains `(1, 1)`! -/
theorem strictRound_inhabited (V : Labels) : Nonempty (StrictRound V) := by
  let E := gridNNEdges V
  let lst := E.toList
  let e : ℕ → Edge := fun t => if h : t < lst.length then lst.get ⟨t, h⟩ else ((0, 0), (0, 0))
  refine ⟨{
    xs := []
    E := E
    roots := V
    g := lst.length
    e := e
    span := ⟨gridNNEdges_allSides V, fun x hx => ⟨x, hx, fun _ _ => Iff.rfl⟩⟩
    fresh := fun _ _ => ⟨by simp, by simp⟩
    cover := fun p hp => by
      have hmem : p ∈ lst := Finset.mem_toList.mpr hp
      obtain ⟨idx, hidx⟩ := List.get_of_mem hmem
      refine ⟨idx.1, idx.2, ?_⟩
      simp only [e, idx.2, ↓reduceDIte]
      exact hidx
    degree := gridNNEdges_degree_le_four V
  }⟩

/-- Helper: any non-empty rectangular box `Icc x0 x1 ×ˢ Icc y0 y1` is a `strictSide`-island! -/
theorem box_island_strictSide {x0 x1 y0 y1 : ℕ} (hx : x0 ≤ x1) (hy : y0 ≤ y1) :
    island strictSide (Icc x0 x1 ×ˢ Icc y0 y1) := by
  let B := Icc x0 x1 ×ˢ Icc y0 y1
  have hrect : rectangle B := by
    intro a ha b hb z h1 h2 h3 h4
    simp only [B, mem_product, mem_Icc] at ha hb ⊢; omega
  refine ⟨⟨(x0, y0), mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, hx⟩, mem_Icc.mpr ⟨le_rfl, hy⟩⟩⟩, ?_⟩
  intro a ha b hb f hf
  have hrow : ∀ (y c d : ℕ), y ∈ Icc y0 y1 → c ∈ Icc x0 x1 → d ∈ Icc x0 x1 →
      (f (c, y) ↔ f (d, y)) := by
    intro y c d hy_m hc hd
    have hstep : ∀ p q : ℕ, p ≤ q → p ∈ Icc x0 x1 → q ∈ Icc x0 x1 → (f (p, y) ↔ f (q, y)) := by
      intro p q hpq hp hq
      apply interval_constant (fun j => f (j, y)) hpq
      intro j hj1 hj2
      have h1 : (j, y) ∈ B := mem_product.mpr ⟨mem_Icc.mpr ⟨by simp at hp; omega, by simp at hq; omega⟩, hy_m⟩
      have h2 : (j + 1, y) ∈ B := mem_product.mpr ⟨mem_Icc.mpr ⟨by simp at hp; omega, by simp at hq; omega⟩, hy_m⟩
      exact hf _ h1 _ h2 ((strictSide_iff _ _).mpr (Or.inl ⟨Or.inl rfl, rfl⟩))
    rcases le_total c d with h | h
    · exact hstep c d h hc hd
    · exact (hstep d c h hd hc).symm
  have hcol : ∀ (x c d : ℕ), x ∈ Icc x0 x1 → c ∈ Icc y0 y1 → d ∈ Icc y0 y1 →
      (f (x, c) ↔ f (x, d)) := by
    intro x c d hx_m hc hd
    have hstep : ∀ p q : ℕ, p ≤ q → p ∈ Icc y0 y1 → q ∈ Icc y0 y1 → (f (x, p) ↔ f (x, q)) := by
      intro p q hpq hp hq
      apply interval_constant (fun j => f (x, j)) hpq
      intro j hj1 hj2
      have h1 : (x, j) ∈ B := mem_product.mpr ⟨hx_m, mem_Icc.mpr ⟨by simp at hp; omega, by simp at hq; omega⟩⟩
      have h2 : (x, j + 1) ∈ B := mem_product.mpr ⟨hx_m, mem_Icc.mpr ⟨by simp at hp; omega, by simp at hq; omega⟩⟩
      exact hf _ h1 _ h2 ((strictSide_iff _ _).mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
    rcases le_total c d with h | h
    · exact hstep c d h hc hd
    · exact (hstep d c h hd hc).symm
  have ha' := mem_product.mp ha
  have hb' := mem_product.mp hb
  exact (hrow a.2 a.1 b.1 ha'.2 ha'.1 hb'.1).trans (hcol b.1 a.2 b.2 hb'.1 ha'.2 hb'.2)

/-- Contrast with `Paper.VacuityAudit.markedSweep_false`: `StrictMarkedSweep d k` is
INHABITED for EVERY `d ≥ 1` and `1 ≤ k ≤ 18` (and in fact for any `k` on a sufficiently large grid)! -/
theorem strictMarkedSweep_inhabited {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ 18) :
    Nonempty (StrictMarkedSweep d k) := by
  let V : Labels := Icc 0 (2 * d + 1) ×ˢ Icc 0 d
  let B0 : Labels := Icc 0 d ×ˢ Icc 0 d
  let B1 : Labels := Icc (d + 1) (2 * d + 1) ×ˢ Icc 0 d
  let E := gridNNEdges V
  let lst := E.toList
  let e : ℕ → Edge := fun t => if h : t < lst.length then lst.get ⟨t, h⟩ else ((0, 0), (0, 0))
  have hrect : rectangle V := by
    intro a ha b hb z h1 h2 h3 h4
    simp only [V, mem_product, mem_Icc] at ha hb ⊢; omega
  have hclosed : crossClosed V := by
    intro a ha b hb
    simp only [V, mem_product, mem_Icc] at ha hb ⊢; omega
  have hB0_sub : B0 ⊆ V := by
    intro p hp; simp only [B0, V, mem_product, mem_Icc] at hp ⊢; omega
  have hB1_sub : B1 ⊆ V := by
    intro p hp; simp only [B1, V, mem_product, mem_Icc] at hp ⊢; omega
  have hcard_x0 : d < (B0.image (coord true)).card := by
    have hsub : Icc 0 d ⊆ B0.image (coord true) := fun a ha =>
      mem_image.mpr ⟨(a, 0), mem_product.mpr ⟨ha, mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩⟩, rfl⟩
    have := card_le_card hsub; rw [Nat.card_Icc] at this; omega
  have hcard_y0 : d < (B0.image (coord false)).card := by
    have hsub : Icc 0 d ⊆ B0.image (coord false) := fun a ha =>
      mem_image.mpr ⟨(0, a), mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩, ha⟩, rfl⟩
    have := card_le_card hsub; rw [Nat.card_Icc] at this; omega
  have hcard_x1 : d < (B1.image (coord true)).card := by
    have hsub : Icc (d + 1) (2 * d + 1) ⊆ B1.image (coord true) := fun a ha =>
      mem_image.mpr ⟨(a, 0), mem_product.mpr ⟨ha, mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩⟩, rfl⟩
    have := card_le_card hsub; rw [Nat.card_Icc] at this; omega
  have hcard_y1 : d < (B1.image (coord false)).card := by
    have hsub : Icc 0 d ⊆ B1.image (coord false) := fun a ha =>
      mem_image.mpr ⟨(d + 1, a), mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, ha⟩, rfl⟩
    have := card_le_card hsub; rw [Nat.card_Icc] at this; omega
  have hblack : StrictBoxes V B0 d k True := {
    indices := {(0, 0)}
    box := fun _ => B0
    count := by simp; omega
    inside := fun _ _ => hB0_sub
    shape := fun _ _ => box_island_strictSide (Nat.zero_le d) (Nat.zero_le d)
    size := fun _ _ b => by cases b <;> assumption
    apart := fun i hi j hj _ _ _ => by simp at hi hj; rw [hi, hj]
    witness := fun i hi => by
      simp only [mem_singleton] at hi; subst hi
      exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩, mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩⟩,
        by simp [B0]⟩
  }
  have hwhite : StrictBoxes V B0 d k False := {
    indices := {(d + 1, 0)}
    box := fun _ => B1
    count := by simp; omega
    inside := fun _ _ => hB1_sub
    shape := fun _ _ => box_island_strictSide (by omega) (Nat.zero_le d)
    size := fun _ _ b => by cases b <;> assumption
    apart := fun i hi j hj _ _ _ => by simp at hi hj; rw [hi, hj]
    witness := fun i hi => by
      simp only [mem_singleton] at hi; subst hi
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩⟩, ?_⟩
      simp only [B0, mem_product, mem_Icc, iff_false, not_and]; omega
  }
  refine ⟨{
    V := V
    E := E
    g := lst.length
    edge := e
    state := fun _ => B0
    rect := hrect
    closed := hclosed
    all := gridNNEdges_allSides V
    sweep := {
      visits := fun p hp => by
        obtain ⟨idx, hidx⟩ := List.get_of_mem (Finset.mem_toList.mpr hp)
        refine ⟨idx.1, idx.2, ?_⟩
        dsimp only [e]; rw [dif_pos idx.2]; exact hidx
      degree := gridNNEdges_degree_le_four V
      updates := fun _ _ _ hn => (hn Iff.rfl).elim
    }
    black := hblack
    white := hwhite
  }⟩

/-- Contrast with `Paper.VacuityAudit.layerInput_zero_false`: `StrictLayerInput 0 loss y`
is inhabited for all `y ≤ 1`! -/
theorem strictLayerInput_zero_inhabited (loss : ℝ) : StrictLayerInput 0 loss 1 :=
  StrictLayerInput.empty rfl le_rfl

/-- Contrast with `Paper.VacuityAudit.layerBoxes_false`: `StrictLayerBoxes` is INHABITED
for `N = 0` (`grid 0 = ∅`) and for `W = ∅` on any probability space with `FlipLaw` and `avgNorm ≤ 1`! -/
theorem strictLayerBoxes_zero_grid_inhabited {Ω I : Type} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype I] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (m : Ω → Finset I → ℝ) (i j : I) (hm : FlipLaw ν m) (hnorm : avgNorm ν m ≤ 1) :
    Nonempty (StrictLayerBoxes ν m i j 0 (fun _ => ∅) Unit) := by
  refine ⟨{
    limit := 1
    loss := 2600
    scale := by norm_num
    inside := fun _ => subset_refl _
    localize := fun W hW => by
      have hW0 : W = ∅ := by
        ext x; simp only [not_mem_empty, iff_false]
        intro hx; have := grid_mem.mp (hW hx); omega
      subst hW0
      refine ⟨fun _ => ∅, ∅, fun _ => True, by simp, fun _ => subset_refl _,
        fun _ _ => by simp, fun A hA C hC _ => ?_⟩
      have hA0 : A = ∅ := subset_empty.mp hA
      have hC0 : C = ∅ := subset_empty.mp hC
      subst hA0; subst hC0
      refine ⟨∅, fun T hT _ => ?_⟩
      have hT0 : T = ∅ := subset_empty.mp hT
      subst hT0
      have hval : ∀ (w : Finset I → ℝ),
          value m (fun _ => (∅ : Finset Unit)) ∅ w = series (scaleCoeff m w) := fun w => by
        funext u; unfold value restrictTo series scaleCoeff; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine StrictLayerEndpoint.unconditioned (i := i) (j := j) rfl hm [] (by simp)
          (by rw [hval]; exact stat_int (flip_stat (flip_scaled hm _)))
          (fun u => Or.inl (by simp [cellTests, value, restrictTo, series])) hnorm
      · refine StrictLayerEndpoint.unconditioned (i := i) (j := j) rfl hm [] (by simp)
          (by rw [hval]; exact stat_int (flip_stat (flip_scaled hm _)))
          (fun u => Or.inr (Or.inr (Or.inl (by simp [cellTests, value, restrictTo, series, switchBit, scaleCoeff]))))
          hnorm
      · refine StrictLayerEndpoint.unconditioned (i := i) (j := j) rfl hm [] (by simp)
          (by rw [hval]; exact stat_int (flip_stat (flip_scaled hm _)))
          (fun u => Or.inr (Or.inl (by simp [cellTests, value, restrictTo, series, switchBit, scaleCoeff])))
          hnorm
      · refine StrictLayerEndpoint.unconditioned (i := i) (j := j) rfl hm [] (by simp)
          (by rw [hval]; exact stat_int (flip_stat (flip_scaled hm _)))
          (fun u => Or.inr (Or.inr (Or.inr (by
            simp only [cellTests, value, restrictTo, series, switchBit, scaleCoeff, ite_true]
            apply sum_congr rfl; intro S _; ring))))
          hnorm
  }⟩

end
end Paper.FixedInterfaces
