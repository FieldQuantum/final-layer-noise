import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Fold

/-!
# SM S10. Exact geometric count for a vertical cut

This is the open-grid light cone used in the numerical cut audit. A pair of
horizontal layers is traversed backwards, odd matching first, then even.
A block may first traverse a pair of vertical layers in the same reverse
order. Each block therefore has one horizontal matching of the cut parity.
Its active crossing rows are bounded by a single interval. Equality holds
at cut zero, which intersects the measured prefix in every target row.

In this count a gate is assigned to its left column, with two binary legs
on the right wire and a copy in the conjugate network. The paper's tensor
search width is a separate quantity.
-/

set_option autoImplicit false
namespace Paper.Empirical.Cuts

open Finset

/-- A row interval with both endpoints included. -/
structure Span where
  lo : ℕ
  hi : ℕ

def Span.has (s : Span) (r : ℕ) : Prop := s.lo ≤ r ∧ r ≤ s.hi

def Span.size (s : Span) : ℕ := s.hi + 1 - s.lo

/-- Open nearest-neighbour edge whose smaller endpoint has parity p. -/
def edge (L p i j : ℕ) : Prop :=
  i < L ∧ j < L ∧ ((i + 1 = j ∧ i % 2 = p) ∨ (j + 1 = i ∧ j % 2 = p))

def expand (L p : ℕ) (s : Span) : Span :=
  ⟨if s.lo % 2 = p then s.lo else s.lo - 1,
    if s.hi % 2 = p ∧ s.hi + 1 < L then s.hi + 1 else s.hi⟩

theorem expand_spec {L p : ℕ} {s : Span} (hp : p < 2)
    (hs : s.lo ≤ s.hi) (hl : s.hi < L) (r : ℕ) :
    (expand L p s).has r ↔ s.has r ∨ ∃ r', edge L p r r' ∧ s.has r' := by
  unfold Span.has expand
  dsimp only
  constructor
  · intro h
    by_cases ha : r < s.lo
    · right
      refine ⟨s.lo, ?_, le_rfl, hs⟩
      unfold edge
      split_ifs at h <;> omega
    by_cases hb : s.hi < r
    · right
      refine ⟨s.hi, ?_, hs, le_rfl⟩
      unfold edge
      split_ifs at h <;> omega
    exact Or.inl ⟨by omega, by omega⟩
  · rintro (h | ⟨j, he, hj⟩)
    · split_ifs <;> omega
    · unfold edge at he
      split_ifs <;> omega

abbrev Active := ℕ → ℕ → Prop

/-- Presence in the backwards cone, at any column, is bounded by s.
At column zero all rows of s are present. -/
structure Profile (L : ℕ) (A : Active) (s : Span) : Prop where
  valid : s.lo ≤ s.hi
  upper : s.hi < L
  covers : ∀ r c, A r c → s.has r
  first : ∀ r, s.has r → A r 0

def query (L r w : ℕ) : Active :=
  fun i j => j < L ∧ r - w ≤ i ∧ (i < r ∨ (i = r ∧ j ≤ L / 2))

theorem query_profile {L r : ℕ} (hr : r < L) (w : ℕ) :
    Profile L (query L r w) ⟨r - w, r⟩ := by
  constructor
  · exact Nat.sub_le _ _
  · exact hr
  · intro i j h
    simp only [query, Span.has] at *
    omega
  · intro i h
    simp only [query, Span.has] at *
    omega

def horizontal (L p : ℕ) (A : Active) : Active :=
  fun r c => A r c ∨ ∃ c', edge L p c c' ∧ A r c'

def vertical (L p : ℕ) (A : Active) : Active :=
  fun r c => A r c ∨ ∃ r', edge L p r r' ∧ A r' c

variable {L : ℕ} {A : Active} {s : Span}

theorem Profile.horizontal_step (h : Profile L A s) (p : ℕ) :
    Profile L (horizontal L p A) s := by
  refine ⟨h.valid, h.upper, ?_, fun r hr => Or.inl (h.first r hr)⟩
  rintro r c (ha | ⟨j,_,ha⟩)
  · exact h.covers r c ha
  · exact h.covers r j ha

theorem Profile.vertical_step (h : Profile L A s) {p : ℕ} (hp : p < 2) :
    Profile L (vertical L p A) (expand L p s) := by
  have hs := h.valid
  have hl := h.upper
  constructor
  · simp only [expand]
    split_ifs <;> omega
  · simp only [expand]
    split_ifs <;> omega
  · intro r c ha
    rw [expand_spec hp hs hl]
    rcases ha with ha | ⟨j,he,ha⟩
    · exact Or.inl (h.covers r c ha)
    · exact Or.inr ⟨j,he,h.covers j c ha⟩
  · intro r hr
    rw [expand_spec hp hs hl] at hr
    rcases hr with hr | ⟨j,he,hr⟩
    · exact Or.inl (h.first r hr)
    · exact Or.inr ⟨j,he,h.first j hr⟩

/-- The nonempty matching layers are specified in reverse time order.
True traverses the vertical odd/even pair before the horizontal pair. -/
def beforePair (L : ℕ) (v : Bool) (A : Active) : Active :=
  if v then vertical L 0 (vertical L 1 A) else A

def spanBefore (L : ℕ) (v : Bool) (s : Span) : Span :=
  if v then expand L 0 (expand L 1 s) else s

theorem Profile.before (h : Profile L A s) (v : Bool) :
    Profile L (beforePair L v A) (spanBefore L v s) := by
  cases v
  · exact h
  · exact (h.vertical_step (by decide : 1 < 2)).vertical_step (by decide : 0 < 2)

def afterPair (L : ℕ) (A : Active) := horizontal L 0 (horizontal L 1 A)

/-- Across c | c+1 check only the matching of the correct parity.
For even c the odd horizontal layer has already been traversed. -/
def atCut (L c : ℕ) (A : Active) : Active :=
  if c % 2 = 0 then horizontal L 1 A else A

theorem Profile.cut (h : Profile L A s) (c : ℕ) : Profile L (atCut L c A) s := by
  unfold atCut
  split
  · exact h.horizontal_step _
  · exact h

noncomputable section
open scoped Classical

def activeRows (L c : ℕ) (A : Active) : Finset ℕ :=
  (range L).filter fun r => atCut L c A r c ∨ atCut L c A r (c + 1)

theorem rows_subset (h : Profile L A s) (c : ℕ) :
    activeRows L c A ⊆ Icc s.lo s.hi := by
  intro r hr
  rw [mem_Icc]
  rcases (mem_filter.mp hr).2 with ha | ha
  · exact (h.cut c).covers _ _ ha
  · exact (h.cut c).covers _ _ ha

theorem rows_first (h : Profile L A s) :
    activeRows L 0 A = Icc s.lo s.hi := by
  refine Subset.antisymm (rows_subset h _) ?_
  intro r hr
  rw [mem_Icc] at hr
  exact mem_filter.mpr ⟨mem_range.mpr (hr.2.trans_lt h.upper), Or.inl ((h.cut 0).first _ hr)⟩

def crossings (L c : ℕ) (A : Active) : List Bool → ℕ
  | [] => 0
  | v :: vs => (activeRows L c (beforePair L v A)).card +
    crossings L c (afterPair L (beforePair L v A)) vs

end

/-- Closed row computation without enumerating any horizontal edges. -/
def sumRows (L : ℕ) (s : Span) : List Bool → ℕ
  | [] => 0
  | v :: vs => (spanBefore L v s).size + sumRows L (spanBefore L v s) vs

theorem count_le (h : Profile L A s) (c : ℕ) (vs : List Bool) :
    crossings L c A vs ≤ sumRows L s vs := by
  induction vs generalizing A s with
  | nil => exact le_rfl
  | cons v vs ih =>
    have h' := h.before v
    have hc := card_le_card (rows_subset h' c)
    rw [Nat.card_Icc] at hc
    exact Nat.add_le_add hc (ih ((h'.horizontal_step 1).horizontal_step 0))

theorem count_first (h : Profile L A s) (vs : List Bool) :
    crossings L 0 A vs = sumRows L s vs := by
  induction vs generalizing A s with
  | nil => rfl
  | cons v vs ih =>
    have h' := h.before v
    rw [crossings, sumRows, rows_first h', Nat.card_Icc, afterPair,
      ih ((h'.horizontal_step 1).horizontal_step 0)]
    rfl

/-- Maximum over all cuts between adjacent columns. -/
noncomputable def width (L r w : ℕ) (vs : List Bool) : ℕ :=
  (range (L - 1)).sup fun c => 4 * crossings L c (query L r w) vs

theorem width_eq {r : ℕ} (hL : 2 ≤ L) (hr : r < L) (w : ℕ) (vs : List Bool) :
    width L r w vs = 4 * sumRows L ⟨r - w, r⟩ vs := by
  have h := query_profile hr w
  apply le_antisymm
  · apply Finset.sup_le
    intro c _
    exact Nat.mul_le_mul_left _ (count_le h c vs)
  · rw [← count_first h vs]
    exact le_sup (f := fun c => 4 * crossings L c (query L r w) vs)
      (mem_range.mpr (by omega : 0 < L - 1))

/-- Compact two-layer expansion. The parity dependence remains visible when
clipping to the top and bottom of the open grid. -/
theorem pair_span (h : s.hi < L) :
    spanBefore L true s = ⟨2 * ((s.lo - 1) / 2),
      min (L - 1) (2 * ((s.hi + 1) / 2) + 1)⟩ := by
  simp only [spanBefore, ite_true, expand]
  congr 1 <;> split_ifs <;> omega

end Paper.Empirical.Cuts
