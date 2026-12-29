import Unconditional.GrowingRegion
import Unconditional.TerminalBridge
import Unconditional.Schedules

/-! Explicit forward collision `Schedule Z_*` on the growing terminal region
`V_s = {x ∈ V : ∀ p ∈ P, d < siteDist x p + s}` for a cell rectangle (SM Sec. III.C). -/

set_option autoImplicit false
namespace FinalLayer.Repaired
open Finset Real
noncomputable section

/-! ### 1. Layer-range gate lists and rectangle terminal edges -/

/-- Gates of the `d`-layer circuit with layer index `t ∈ [a, b)`. -/
def allGatesRange (L d a b : ℕ) : List (GatePos L d × (Site L × Site L)) :=
  (List.range' a (b - a)).flatMap fun t =>
    if h : t < d then layerIndexed L d ⟨t, h⟩ else []

/-- Terminal edges of `V` (with boundary set `P`) in layers `[a, b)`. -/
def termEdgesRange (L d : ℕ) (V P : Finset (Site L)) (a b : ℕ) : List (Site L × Site L) :=
  ((allGatesRange L d a b).filter fun g => isTermGate d V P g.1).map Prod.snd

theorem allGatesRange_append (L d : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    allGatesRange L d a c = allGatesRange L d a b ++ allGatesRange L d b c := by
  unfold allGatesRange
  rw [← List.flatMap_append]
  have hr := @List.range'_append a (b - a) (c - b) 1
  rw [one_mul, Nat.add_sub_cancel' hab, show b - a + (c - b) = c - a by omega] at hr
  rw [hr]

theorem allGatesRange_eq_allGatesFrom (L d : ℕ) :
    ∀ (a : ℕ) (ha : a ≤ d), allGatesRange L d a d = allGatesFrom L d a ha
  | a, ha => by
    by_cases hlt : a < d
    · rw [allGatesFrom_eq_cons L d a hlt, allGatesRange]
      have hs : d - a = (d - (a + 1)) + 1 := by omega
      rw [hs, List.range'_succ]
      simp [allGatesRange, hlt, ← allGatesRange_eq_allGatesFrom L d (a + 1) hlt]
    · have hae : a = d := by omega
      subst hae
      rw [allGatesFrom_eq_nil, allGatesRange, Nat.sub_self, List.range'_zero, List.flatMap_nil]
termination_by a => d - a

theorem allGatesRange_zero_d (L d : ℕ) : allGatesRange L d 0 d = allGates L d :=
  allGatesRange_eq_allGatesFrom L d 0 (Nat.zero_le d)

theorem termEdgesRange_append (L d : ℕ) (V P : Finset (Site L)) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    termEdgesRange L d V P a c =
      termEdgesRange L d V P a b ++ termEdgesRange L d V P b c := by
  simp only [termEdgesRange, allGatesRange_append L d hab hbc, List.filter_append, List.map_append]

theorem termEdgesRange_zero_d (L d : ℕ) (V P : Finset (Site L)) :
    termEdgesRange L d V P 0 d = rectTermEdges L d V P := by
  simp only [termEdgesRange, rectTermEdges, allGatesRange_zero_d]

theorem mem_allGatesRange_iff {L d a b : ℕ} (hb : b ≤ d)
    (g : GatePos L d) (e : Site L × Site L) :
    (g, e) ∈ allGatesRange L d a b ↔ a ≤ g.1.1 ∧ g.1.1 < b ∧ e = g.2.1 := by
  simp only [allGatesRange, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, hm⟩
    have htd : t < d := by omega
    rw [dif_pos htd] at hm
    simp only [layerIndexed, List.mem_map, List.mem_attach, true_and, Subtype.exists,
      Prod.mk.injEq, mem_matchingList_iff] at hm
    obtain ⟨e', _, rfl, rfl⟩ := hm
    exact ⟨h1, by dsimp only; omega, rfl⟩
  · rintro ⟨h1, h2, rfl⟩
    refine ⟨g.1.1, ⟨h1, by omega⟩, ?_⟩
    rw [dif_pos g.1.2]
    exact List.mem_map.mpr ⟨⟨g.2.1, (mem_matchingList_iff _ _).mpr g.2.2⟩, List.mem_attach _ _, rfl⟩

theorem mem_termEdgesRange_iff {L d a b : ℕ} (hb : b ≤ d)
    (V P : Finset (Site L)) (e : Site L × Site L) :
    e ∈ termEdgesRange L d V P a b ↔
      ∃ (t : Fin d), a ≤ t.1 ∧ t.1 < b ∧ e ∈ matchingSet L (layerPhase t.1) ∧
        e.1 ∈ V ∧ e.2 ∈ V ∧
        ∀ p ∈ P, d < siteDist e.1 p + t.1 + 1 ∧ d < siteDist e.2 p + t.1 + 1 := by
  simp only [termEdgesRange, List.mem_map, List.mem_filter, isTermGate,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨g, e'⟩, ⟨hm, h1, h2, h3⟩, rfl⟩
    obtain ⟨ha, hbl, rfl⟩ := (mem_allGatesRange_iff hb g e').mp hm
    exact ⟨g.1, ha, hbl, g.2.2, h1, h2, h3⟩
  · rintro ⟨t, ha, hbl, hms, h1, h2, h3⟩
    exact ⟨(⟨t, ⟨e, hms⟩⟩, e), ⟨(mem_allGatesRange_iff hb ⟨t, ⟨e, hms⟩⟩ e).mpr ⟨ha, hbl, rfl⟩,
      h1, h2, h3⟩, rfl⟩

theorem termEdgesRange_covers_four {L d s : ℕ} (hs : s + 4 ≤ d)
    (V P : Finset (Site L)) {x y : Site L} (hx : x ∈ V) (hy : y ∈ V)
    (hne : x ≠ y) (hside : side (sitePoint x) (sitePoint y))
    (hdx : ∀ p ∈ P, d < siteDist x p + s) (hdy : ∀ p ∈ P, d < siteDist y p + s) :
    (x, y) ∈ termEdgesRange L d V P s (s + 4) ∨
      (y, x) ∈ termEdgesRange L d V P s (s + 4) := by
  obtain ⟨ph, hph⟩ := matchingSet_covers_sides hne hside
  let off := (ph.1 + 4 - s % 4) % 4
  let t : Fin d := ⟨s + off, by omega⟩
  have hphase : layerPhase t.1 = ph := Fin.ext (by simp [layerPhase, t, off]; omega)
  rw [← hphase] at hph
  rcases hph with hm | hm
  · left; exact (mem_termEdgesRange_iff hs V P (x, y)).mpr
      ⟨t, by dsimp [t]; omega, by dsimp [t]; omega, hm, hx, hy,
       fun p hp => ⟨by have := hdx p hp; dsimp [t]; omega, by have := hdy p hp; dsimp [t]; omega⟩⟩
  · right; exact (mem_termEdgesRange_iff hs V P (y, x)).mpr
      ⟨t, by dsimp [t]; omega, by dsimp [t]; omega, hm, hy, hx,
       fun p hp => ⟨by have := hdy p hp; dsimp [t]; omega, by have := hdx p hp; dsimp [t]; omega⟩⟩

/-- Convert a site pair to a `Point`-level edge. -/
def ptEdge {L : ℕ} (e : Site L × Site L) : Edge := (sitePoint e.1, sitePoint e.2)

/-- Convert a finite list of edges into a function `ℕ → Edge` padded with `((0, 0), (0, 0))`. -/
def listEdgeFn (l : List Edge) (j : ℕ) : Edge := l[j]?.getD ((0, 0), (0, 0))

theorem incident_pt_termEdges_le {L d a b : ℕ} (hb : b ≤ d)
    (V P : Finset (Site L)) (E : Finset Edge)
    (hE : ∀ e ∈ E, e ∈ (termEdgesRange L d V P a b).map ptEdge) (p : Point) :
    (incident E p).card ≤ b - a := by
  have hmem_t : ∀ e ∈ E, ∃ ph : Fin 4, ∃ e0 ∈ matchingSet L ph, ptEdge e0 = e ∧
      ∃ k ∈ range (b - a), layerPhase (a + k) = ph := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp (hE e he)
    obtain ⟨t, ha, hbl, hms, _⟩ := (mem_termEdgesRange_iff hb V P e0).mp he0
    exact ⟨layerPhase t.1, e0, hms, rfl, t.1 - a, mem_range.mpr (by omega), by
      congr 1; omega⟩
  have hcov : ∀ ph : Fin 4, (E.filter fun e => (e.1 = p ∨ e.2 = p) ∧
      ∃ e0 ∈ matchingSet L ph, ptEdge e0 = e).card ≤ 1 := by
    intro ph
    rw [Finset.card_le_one]
    intro e₁ h₁ e₂ h₂
    obtain ⟨_, hp1, s₁, hs1, rfl⟩ := mem_filter.mp h₁
    obtain ⟨_, hp2, s₂, hs2, rfl⟩ := mem_filter.mp h₂
    by_cases heq : s₁ = s₂
    · rw [heq]
    · have hd := matchingSet_disjoint ph hs1 hs2 heq
      exfalso
      rcases hp1 with c1 | c1 <;> rcases hp2 with c2 | c2
      · exact hd.1 (sitePoint_injective (c1.trans c2.symm))
      · exact hd.2.1 (sitePoint_injective (c1.trans c2.symm))
      · exact hd.2.2.1 (sitePoint_injective (c1.trans c2.symm))
      · exact hd.2.2.2 (sitePoint_injective (c1.trans c2.symm))
  -- Also simpler: if `b - a = 4` (or general `b - a`), map each `e ∈ incident E p` to an index `k ∈ range (b - a)` with `e ∈ matchingSet (a + k)`
  have hsub : incident E p ⊆ (range (b - a)).biUnion fun k =>
      E.filter fun e => (e.1 = p ∨ e.2 = p) ∧ ∃ e0 ∈ matchingSet L (layerPhase (a + k)), ptEdge e0 = e := by
    intro e he
    obtain ⟨heE, hpe⟩ := mem_filter.mp he
    obtain ⟨ph, e0, hms, rfl, k, hk, hph⟩ := hmem_t e heE
    exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨heE, hpe, e0, hph ▸ hms, rfl⟩⟩
  calc (incident E p).card
      ≤ ∑ k ∈ range (b - a), (E.filter fun e => (e.1 = p ∨ e.2 = p) ∧
          ∃ e0 ∈ matchingSet L (layerPhase (a + k)), ptEdge e0 = e).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _k ∈ range (b - a), 1 := sum_le_sum fun k _ => hcov _
    _ = b - a := by simp

theorem pt_side_of_site_side {L : ℕ} {x y : Site L} (h : siteDist x y = 1) :
    side (sitePoint x) (sitePoint y) := by
  simp only [side, touch, sitePoint]; simp only [siteDist] at h; omega

theorem siteDist_of_pt_side {L : ℕ} {x y : Site L} (hne : x ≠ y)
    (h : side (sitePoint x) (sitePoint y)) : siteDist x y = 1 := by
  simp only [side, touch, sitePoint] at h; simp only [siteDist]
  rcases eq_or_ne x.1.1 y.1.1 with hx | hx
  · have hy : x.2.1 ≠ y.2.1 := fun hy => hne (Prod.ext (Fin.ext hx) (Fin.ext hy)); omega
  · omega

theorem card_edges_le_two_mul {V : Labels} {E : Finset Edge}
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2)
    (hdeg : ∀ x, (incident E x).card ≤ 4) : E.card ≤ 2 * V.card := by
  have h1 : 2 * E.card = ∑ e ∈ E, (V.filter fun x => e.1 = x ∨ e.2 = x).card := by
    have : ∀ e ∈ E, (V.filter fun x => e.1 = x ∨ e.2 = x).card = 2 := by
      intro e he
      have ⟨h1, h2, hne⟩ := hE e he
      have heq : (V.filter fun x => e.1 = x ∨ e.2 = x) = {e.1, e.2} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨fun ⟨_, hx⟩ => hx.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
          fun hx => hx.elim (fun h => ⟨h ▸ h1, Or.inl h.symm⟩) (fun h => ⟨h ▸ h2, Or.inr h.symm⟩)⟩
      rw [heq, card_pair hne]
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
  have h2 : (∑ e ∈ E, (V.filter fun x => e.1 = x ∨ e.2 = x).card) =
      ∑ x ∈ V, (incident E x).card := by
    simp_rw [card_filter]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun x _ => (card_filter _ _).symm
  have h3 : (∑ x ∈ V, (incident E x).card) ≤ 4 * V.card :=
    (sum_le_sum fun x _ => hdeg x).trans (by simp [mul_comm])
  omega

/-! ### 2. Commutation & equivalence between `swapFlow` and `grow`/`propagate` -/

private theorem newSite_comm (x y : Point) (f : TestFn) :
    newSite x (newSite y f) = newSite y (newSite x f) := by
  funext S; simp only [newSite, Finset.insert_comm x y S]; ring

private theorem newSite_comm_gateStep {x : Point} {e : Edge}
    (h1 : x ≠ e.1) (h2 : x ≠ e.2) (f : TestFn) :
    newSite x (gateStep e f) = gateStep e (newSite x f) := by
  funext S
  have hm1 : e.1 ∈ insert x S ↔ e.1 ∈ S := by simp [Ne.symm h1]
  have hm2 : e.2 ∈ insert x S ↔ e.2 ∈ S := by simp [Ne.symm h2]
  have hw : white e (insert x S) = insert x (white e S) := by
    ext z; simp only [white, mem_erase, mem_insert]; constructor
    · rintro ⟨a, b, rfl | c⟩; exact Or.inl rfl; exact Or.inr ⟨a, b, c⟩
    · rintro (rfl | ⟨a, b, c⟩); exact ⟨h2, h1, Or.inl rfl⟩; exact ⟨a, b, Or.inr c⟩
  have hb : black e (insert x S) = insert x (black e S) := by
    ext z; simp only [black, mem_insert]; tauto
  simp only [newSite, gateStep, hm1, hm2, hw, hb]
  by_cases h : e.1 ∈ S ↔ e.2 ∈ S
  · simp [h]
  · simp [h]; ring

private theorem grow_append (xs ys : List Point) (f : TestFn) :
    grow (xs ++ ys) f = grow xs (grow ys f) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.cons_append, grow, ih]

private theorem grow_comm_newSite (xs : List Point) (y : Point) (f : TestFn) :
    grow xs (newSite y f) = newSite y (grow xs f) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [grow, ih, newSite_comm, ← grow]

private theorem grow_nodup_eq (xs : List Point) (hnd : xs.Nodup) (A : Labels)
    (hdisj : ∀ x ∈ xs, x ∉ A) (f : TestFn) :
    grow xs f A = (2 / 3 : ℝ) ^ xs.length * ∑ T ∈ xs.toFinset.powerset, f (A ∪ T) := by
  induction xs generalizing A with
  | nil => simp [grow]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hxA : x ∉ A := hdisj x List.mem_cons_self
    have hxR : x ∉ rest.toFinset := by simpa using hnd.1
    rw [grow, newSite, List.length_cons, pow_succ,
      ih hnd.2 A (fun y hy => hdisj y (List.mem_cons_of_mem x hy)),
      ih hnd.2 (insert x A) (fun y hy h => by
        rcases mem_insert.mp h with rfl | hA
        · exact hnd.1 hy
        · exact hdisj y (List.mem_cons_of_mem x hy) hA)]
    rw [← mul_add, List.toFinset_cons, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun T₁ h₁ T₂ h₂ heq => by
        have ht1 : x ∉ T₁ := fun h => hxR (mem_powerset.mp h₁ h)
        have ht2 : x ∉ T₂ := fun h => hxR (mem_powerset.mp h₂ h)
        ext z; by_cases hz : z = x
        · subst hz; simp [ht1, ht2]
        · have := Finset.ext_iff.mp heq z; simpa [hz] using this)]
      have hcongr : (∑ T ∈ rest.toFinset.powerset, f (insert x A ∪ T)) =
          ∑ T ∈ rest.toFinset.powerset, f (A ∪ insert x T) :=
        sum_congr rfl fun T _ => congrArg f (by rw [insert_union, union_insert])
      rw [hcongr]; ring
    · refine disjoint_left.mpr fun T h1 h2 => ?_
      obtain ⟨U, _, rfl⟩ := mem_image.mp h2
      exact hxR (mem_powerset.mp h1 (mem_insert_self x U))

private theorem propagate_congr (e₁ e₂ : ℕ → Edge) (g : ℕ) (he : ∀ j < g, e₁ j = e₂ j)
    (f : TestFn) : propagate e₁ g f = propagate e₂ g f := by
  induction g generalizing f with
  | zero => rfl
  | succ g ih =>
    simp only [propagate, he g (Nat.lt_succ_self g)]
    exact ih (fun j hj => he j (Nat.lt_succ_of_lt hj)) _

private theorem propagate_append (l₁ l₂ : List Edge) (f : TestFn) :
    propagate (listEdgeFn (l₁ ++ l₂)) (l₁ ++ l₂).length f =
      propagate (listEdgeFn l₁) l₁.length (propagate (listEdgeFn l₂) l₂.length f) := by
  induction l₂ using List.reverseRecOn generalizing f with
  | nil => simp [propagate]
  | append_singleton prev e ih =>
    have h1 : (l₁ ++ (prev ++ [e])).length = (l₁ ++ prev).length + 1 := by simp; omega
    have h2 : (prev ++ [e]).length = prev.length + 1 := by simp
    rw [h1, h2, propagate, propagate]
    have hl1 : listEdgeFn (l₁ ++ (prev ++ [e])) (l₁ ++ prev).length = e := by
      simp only [listEdgeFn, ← List.append_assoc, List.getElem?_concat_length, Option.getD_some]
    have hl2 : listEdgeFn (prev ++ [e]) prev.length = e := by
      simp only [listEdgeFn, List.getElem?_concat_length, Option.getD_some]
    rw [hl1, hl2]
    rw [propagate_congr (listEdgeFn (l₁ ++ (prev ++ [e]))) (listEdgeFn (l₁ ++ prev))
      (l₁ ++ prev).length (fun j hj => by
        simp only [listEdgeFn, ← List.append_assoc, List.getElem?_append_left hj])]
    rw [ih (gateStep e f)]
    exact congrArg (propagate (listEdgeFn l₁) l₁.length)
      (propagate_congr (listEdgeFn (prev ++ [e])) (listEdgeFn prev) prev.length
        (fun j hj => by simp only [listEdgeFn, List.getElem?_append_left hj]) _).symm

private theorem grow_comm_gateStep (xs : List Point) {e : Edge}
    (h1 : e.1 ∉ xs) (h2 : e.2 ∉ xs) (f : TestFn) :
    grow xs (gateStep e f) = gateStep e (grow xs f) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx1 : x ≠ e.1 := fun h => h1 (h ▸ List.mem_cons_self)
    have hx2 : x ≠ e.2 := fun h => h2 (h ▸ List.mem_cons_self)
    rw [grow, ih (fun h => h1 (List.mem_cons_of_mem x h)) (fun h => h2 (List.mem_cons_of_mem x h)),
      newSite_comm_gateStep hx1 hx2, ← grow]

private theorem propagate_comm_grow (e : ℕ → Edge) (g : ℕ) (xs : List Point)
    (h : ∀ j < g, (e j).1 ∉ xs ∧ (e j).2 ∉ xs) (f : TestFn) :
    propagate e g (grow xs f) = grow xs (propagate e g f) := by
  induction g generalizing f with
  | zero => rfl
  | succ g ih =>
    have hg := h g (Nat.lt_succ_self g)
    rw [propagate, propagate, ← grow_comm_gateStep xs hg.1 hg.2 f]
    exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) _

private theorem generated_grow {V : Labels} {μ : SwapLaw} (h : Generated V μ)
    (xs : List Point) (hnd : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ V) :
    Generated (V ∪ xs.toFinset) (fun f => μ (grow xs f)) := by
  induction xs generalizing V μ with
  | nil => simpa [grow] using h
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    have hxV : x ∉ V := hdisj x List.mem_cons_self
    have h1 := ih (Generated.add h x hxV) hnd.2 (fun y hy hm => by
      rcases mem_insert.mp hm with rfl | hV
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem x hy) hV)
    rwa [insert_union, ← union_insert, ← List.toFinset_cons] at h1

private theorem generated_propagate {V : Labels} {μ : SwapLaw} (h : Generated V μ)
    (e : ℕ → Edge) (g : ℕ) (he : ∀ j < g, (e j).1 ∈ V ∧ (e j).2 ∈ V ∧ (e j).1 ≠ (e j).2) :
    Generated V (fun f => μ (propagate e g f)) := by
  induction g with
  | zero => exact h
  | succ g ih =>
    have hg := he g (Nat.lt_succ_self g)
    exact Generated.move (ih fun j hj => he j (Nat.lt_succ_of_lt hj)) (e g) hg.1 hg.2.1 hg.2.2

private theorem gateStep_le {f g : TestFn} (h : ∀ S, f S ≤ g S) (e : Edge) (S : Labels) :
    gateStep e f S ≤ gateStep e g S := by
  unfold gateStep; split_ifs
  · exact h S
  · linarith [h (white e S), h (black e S)]

private theorem propagate_le_const (e : ℕ → Edge) (g : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∀ {f : TestFn}, (∀ S, f S ≤ c) → ∀ S, propagate e g f S ≤ c := by
  induction g with
  | zero => intro f hf S; exact hf S
  | succ g ih =>
    intro f hf S; rw [propagate]
    refine ih (fun T => ?_) S
    unfold gateStep; split_ifs
    · exact hf T
    · linarith [hf (white (e g) T), hf (black (e g) T)]

private theorem grow_le_pow_const (xs : List Point) (S : Labels) (c : ℝ) :
    ∀ {f : TestFn}, (∀ T, f T ≤ c) → grow xs f S ≤ (4 / 3 : ℝ) ^ xs.length * c := by
  induction xs generalizing S with
  | nil => intro f hf; simpa [grow] using hf S
  | cons x rest ih =>
    intro f hf; rw [grow, newSite, List.length_cons, pow_succ]
    linarith [ih S hf, ih (insert x S) hf]

private theorem grow_mono_set (xs : List Point) {f g : TestFn} (h : ∀ S, f S ≤ g S) (S : Labels) :
    grow xs f S ≤ grow xs g S := by
  induction xs generalizing S with
  | nil => exact h S
  | cons x rest ih => rw [grow, grow, newSite, newSite]; linarith [ih S, ih (insert x S)]

private theorem swapFlow_univ_eq_grow_propagate {L : ℕ} (V : Finset (Site L))
    (l : List (↥V × ↥V)) :
    ∀ f : TestFn,
      (∑ S : Finset ↥V, swapFlow (univ : Finset ↥V) (fun j => l[j]?) l.length S *
        f (S.image fun x => sitePoint x.1)) =
      grow (V.image sitePoint).toList
        (propagate (listEdgeFn (l.map fun e => ptEdge (e.1.1, e.2.1))) l.length f) ∅ := by
  have hinj : Function.Injective (fun x : ↥V => sitePoint x.1) :=
    sitePoint_injective.comp Subtype.val_injective
  induction l using List.reverseRecOn with
  | nil =>
    intro f
    simp only [List.length_nil, swapFlow, seed_value, subset_univ, ↓reduceIte, card_univ,
      Fintype.card_coe, List.map_nil, propagate]
    rw [grow_nodup_eq _ (nodup_toList _) ∅ (fun _ _ => not_mem_empty _),
      ← Finset.mul_sum, length_toList, card_image_of_injective V sitePoint_injective, Finset.toList_toFinset]
    congr 1
    refine Finset.sum_nbij (fun S : Finset ↥V => S.image fun x => sitePoint x.1)
      (fun S _ => mem_powerset.mpr fun p hp => by
        obtain ⟨x, _, rfl⟩ := mem_image.mp hp; exact mem_image_of_mem _ x.2)
      (fun S₁ _ S₂ _ heq => by
        ext x; have := Finset.ext_iff.mp heq (sitePoint x.1)
        simpa only [mem_image, hinj.eq_iff, exists_eq_right] using this)
      (fun T hT => by
        let S : Finset ↥V := univ.filter fun x => sitePoint x.1 ∈ T
        refine ⟨S, mem_univ _, ?_⟩
        ext p; simp only [S, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hp
          obtain ⟨v, hv, rfl⟩ := mem_image.mp (mem_powerset.mp hT hp)
          exact ⟨⟨v, hv⟩, hp, rfl⟩)
      (fun S _ => by simp)
  | append_singleton prev e ih =>
    intro f
    have hlen : (prev ++ [e]).length = prev.length + 1 := by simp
    rw [hlen, flow_test]
    have hlast : (prev ++ [e])[prev.length]? = some e := by simp
    have hpref : ∀ S, swapFlow (univ : Finset ↥V) (fun j => (prev ++ [e])[j]?) prev.length S =
        swapFlow (univ : Finset ↥V) (fun j => prev[j]?) prev.length S :=
      fun S => swapFlow_congr _ _ _ _ (fun j hj => by rw [List.getElem?_append_left hj]) S
    rw [hlast]
    have hstep : ∀ S : Finset ↥V,
        optMoveSwap (some e) (fun R => f (R.image fun x => sitePoint x.1)) S =
        gateStep (ptEdge (e.1.1, e.2.1)) f (S.image fun x => sitePoint x.1) := by
      intro S
      have hm1 : sitePoint e.1.1 ∈ S.image (fun x => sitePoint x.1) ↔ e.1 ∈ S := by
        simp [hinj.eq_iff]
      have hm2 : sitePoint e.2.1 ∈ S.image (fun x => sitePoint x.1) ↔ e.2 ∈ S := by
        simp [hinj.eq_iff]
      have hcl : (clearEdge e S).image (fun x => sitePoint x.1) =
          white (ptEdge (e.1.1, e.2.1)) (S.image fun x => sitePoint x.1) := by
        ext p; simp only [clearEdge, white, ptEdge, mem_image, mem_erase]
        constructor
        · rintro ⟨x, ⟨h2, h1, hx⟩, rfl⟩
          exact ⟨fun h => h2 (hinj h), fun h => h1 (hinj h), x, hx, rfl⟩
        · rintro ⟨h2, h1, x, hx, rfl⟩
          exact ⟨x, ⟨fun h => h2 (congrArg (fun z => sitePoint z.1) h),
            fun h => h1 (congrArg (fun z => sitePoint z.1) h), hx⟩, rfl⟩
      have hfl : (fillEdge e S).image (fun x => sitePoint x.1) =
          black (ptEdge (e.1.1, e.2.1)) (S.image fun x => sitePoint x.1) := by
        ext p; simp [fillEdge, black, ptEdge]
      simp only [optMoveSwap, moveSwap, gateStep, ptEdge, hm1, hm2]
      by_cases h : e.1 ∈ S ↔ e.2 ∈ S
      · simp [h]
      · simp only [h, ↓reduceIte]; rw [hcl, hfl]; rfl
    simp_rw [hpref, hstep]
    rw [ih (gateStep (ptEdge (e.1.1, e.2.1)) f)]
    congr 1
    rw [List.map_append, List.map_singleton]
    rw [propagate]
    have hmlast : listEdgeFn (prev.map (fun e => ptEdge (e.1.1, e.2.1)) ++ [ptEdge (e.1.1, e.2.1)])
        prev.length = ptEdge (e.1.1, e.2.1) := by
      have : prev.length = (prev.map fun e : ↥V × ↥V => ptEdge (e.1.1, e.2.1)).length := by simp
      simp only [listEdgeFn]; conv_lhs => rw [this]
      rw [List.getElem?_concat_length, Option.getD_some]
    rw [hmlast]
    exact (propagate_congr _ _ prev.length (fun j hj => by
      have hj' : j < (prev.map fun e : ↥V × ↥V => ptEdge (e.1.1, e.2.1)).length := by
        simpa only [List.length_map] using hj
      simp only [listEdgeFn, List.getElem?_append_left hj']) _).symm

/-! ### 3. Rectangle forward `Schedule Z_*` -/

/-- Monotone growing region `V_s = {x ∈ V : ∀ p ∈ P, d < siteDist x p + s}` in `Site L`. -/
def growRegion {L : ℕ} (d : ℕ) (V P : Finset (Site L)) (s : ℕ) : Finset (Site L) :=
  V.filter fun x => ∀ p ∈ P, d < siteDist x p + s

theorem log_four_thirds_le_one : log (4 / 3 : ℝ) ≤ 1 := by
  have := log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  linarith

private theorem grow_sdiff_eq (A B : Labels) (hAB : A ⊆ B) (f : TestFn) :
    grow B.toList f ∅ = grow A.toList (grow (B \ A).toList f) ∅ := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hnd : (A.toList ++ (B \ A).toList).Nodup :=
    List.nodup_append.mpr ⟨nodup_toList A, nodup_toList _,
      fun x hx1 hx2 => disjoint_left.mp hdisj (mem_toList.mp hx1) (mem_toList.mp hx2)⟩
  have hset : (A.toList ++ (B \ A).toList).toFinset = B := by
    rw [List.toFinset_append, Finset.toList_toFinset, Finset.toList_toFinset, union_sdiff_of_subset hAB]
  rw [← grow_append,
    grow_nodup_eq B.toList (nodup_toList B) ∅ (fun _ _ => not_mem_empty _),
    grow_nodup_eq (A.toList ++ (B \ A).toList) hnd ∅ (fun _ _ => not_mem_empty _),
    hset, Finset.toList_toFinset]
  have hlen' : (A.toList ++ (B \ A).toList).length = B.toList.length := by
    rw [List.length_append, length_toList, length_toList, length_toList, add_comm, card_sdiff_add_card_eq_card hAB]
  rw [hlen']

open Classical in
private theorem spans_of_corner_bdy {x0 x1 y0 y1 : ℕ}
    (Vall Vs : Labels) (hVs : Vs ⊆ Vall)
    (hrect : ∀ p : Point, p ∈ Vall ↔ x0 ≤ p.1 ∧ p.1 < x1 ∧ y0 ≤ p.2 ∧ p.2 < y1)
    (E : Finset Edge) (hall : allSides Vs E) :
    spans Vs E (Vs.filter fun p => p = (x0, y0) ∨ ∃ q ∈ Vall \ Vs, side p q) := by
  refine ⟨hall, fun p hp => ?_⟩
  let roots := Vs.filter fun p => p = (x0, y0) ∨ ∃ q ∈ Vall \ Vs, side p q
  suffices h : ∀ n : ℕ, ∀ p ∈ Vs, (p.1 - x0) + (p.2 - y0) = n → ∃ r ∈ roots, linked side Vs p r from
    h _ p hp rfl
  intro n; induction n with
  | zero =>
    intro p hp hn
    have hpr := (hrect p).mp (hVs hp)
    have hpe : p = (x0, y0) := Prod.ext (by omega) (by omega)
    exact ⟨p, mem_filter.mpr ⟨hp, Or.inl hpe⟩, fun _ _ => Iff.rfl⟩
  | succ n ih =>
    intro p hp hn
    have hpr := (hrect p).mp (hVs hp)
    by_cases hx : x0 < p.1
    · let q : Point := (p.1 - 1, p.2)
      have hqV : q ∈ Vall := (hrect q).mpr ⟨by dsimp [q]; omega, by dsimp [q]; omega, hpr.2.2.1, hpr.2.2.2⟩
      have hspq : side p q := ⟨⟨by dsimp [q]; omega, by dsimp [q]; omega,
        by dsimp [q]; omega, by dsimp [q]; omega⟩, Or.inr rfl⟩
      by_cases hqs : q ∈ Vs
      · obtain ⟨r, hr, hlink⟩ := ih q hqs (by dsimp [q]; omega)
        exact ⟨r, hr, fun f hf => (hf p hp q hqs hspq).trans (hlink f hf)⟩
      · exact ⟨p, mem_filter.mpr ⟨hp, Or.inr ⟨q, mem_sdiff.mpr ⟨hqV, hqs⟩, hspq⟩⟩, fun _ _ => Iff.rfl⟩
    · let q : Point := (p.1, p.2 - 1)
      have hqV : q ∈ Vall := (hrect q).mpr ⟨hpr.1, hpr.2.1, by dsimp [q]; omega, by dsimp [q]; omega⟩
      have hspq : side p q := ⟨⟨by dsimp [q]; omega, by dsimp [q]; omega,
        by dsimp [q]; omega, by dsimp [q]; omega⟩, Or.inl rfl⟩
      by_cases hqs : q ∈ Vs
      · obtain ⟨r, hr, hlink⟩ := ih q hqs (by dsimp [q]; omega)
        exact ⟨r, hr, fun f hf => (hf p hp q hqs hspq).trans (hlink f hf)⟩
      · exact ⟨p, mem_filter.mpr ⟨hp, Or.inr ⟨q, mem_sdiff.mpr ⟨hqV, hqs⟩, hspq⟩⟩, fun _ _ => Iff.rfl⟩

theorem cellRect_card_le_of_side {L d ax bx ay by_ K : ℕ} (hd : 1 ≤ d)
    (hL : 20 * d * blockSide d ≤ L) (hax : ax < bx) (hay : ay < by_)
    (hbx : bx ≤ numCells L d) (hby : by_ ≤ numCells L d)
    (hxs : bx - ax ≤ 3 * K) (hys : by_ - ay ≤ 3 * K) :
    (cellRect L d ax bx ay by_).card ≤ (120 * d * K) ^ 2 := by
  have h1d : ∀ a b : ℕ, a ≤ b → b - a ≤ 3 * K →
      partStart L (numCells L d) b - partStart L (numCells L d) a ≤ 120 * d * K := by
    intro a b hab hba
    suffices h : ∀ k : ℕ, partStart L (numCells L d) (a + k) ≤
        partStart L (numCells L d) a + k * (40 * d) by
      have hk := h (b - a)
      rw [Nat.add_sub_cancel' hab] at hk
      have hm : (b - a) * (40 * d) ≤ 120 * d * K :=
        (Nat.mul_le_mul_right _ hba).trans_eq (by ring)
      omega
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hs := (cellStart_step_bounds hd hL (a + k)).2
      rw [Nat.succ_mul, show a + (k + 1) = a + k + 1 by omega]
      omega
  rw [cellRect_card_eq hd hL hbx hby, sq]
  exact Nat.mul_le_mul (h1d ax bx hax.le hxs) (h1d ay by_ hay.le hys)

set_option maxHeartbeats 2000000 in
/-- Explicit `Schedule Z_*` on a cell rectangle for `t₀ = d / 2` and any threshold `t ≥ 1`
satisfying `2 * (120 * d * K)^2 * exp (-t) ≤ 1`. -/
theorem rect_forward_schedule {L d ax bx ay by_ K : ℕ} (hd : 4 ≤ d)
    (hL : 20 * d * blockSide d ≤ L) (hax : ax < bx) (hay : ay < by_)
    (hbx : bx ≤ numCells L d) (hby : by_ ≤ numCells L d)
    (hxs : bx - ax ≤ 3 * K) (hys : by_ - ay ≤ 3 * K)
    (occ : Finset Point) (hocc : occ ⊆ boxCells ax bx ay by_)
    (U : Finset (Site L)) (hUV : U ⊆ cellRect L d ax bx ay by_)
    (t : ℝ) (ht : 1 ≤ t) (ht_exp : 2 * ((120 * d * K : ℕ) : ℝ) ^ 2 * exp (-t) ≤ 1) :
    let V := cellRect L d ax bx ay by_
    let A := occ.biUnion (cellSites L d)
    let P := nearBdy d V A
    let b := (occ ∩ artSideCells (numCells L d) ax bx ay by_).card
    let t₀ := d / 2
    let lateLen := (termEdgesRange L d V P t₀ d).length
    let Z := ∑ S : Finset (Site L), swapFlow U (rectHeisSeq L d V P) lateLen S
    let α := (log (5 / 4) / 8) / t
    let B := 5600 * (b : ℝ) * (d : ℝ) + 2 * α
    let initial := ((120 * d * K : ℕ) : ℝ) ^ 2
    let extra := 2800 * (b : ℝ) * (d : ℝ)
    let groups := (d - t₀) / 4
    ∃ s : Schedule Z,
      forwardCost (scheduleForward s) =
        extra + (exp (-α * groups) * initial + B / α) := by
  classical
  intro V A P b t₀ lateLen Z α B initial extra groups
  set M := numCells L d
  set x0 := partStart L M ax
  set x1 := partStart L M bx
  set y0 := partStart L M ay
  set y1 := partStart L M by_
  have hM : 0 < M := numCells_pos (by omega) hL
  have hML : M ≤ L := numCells_le_L (by omega) hL
  have hx1_le : x1 ≤ L := (partStart_mono hbx).trans_eq (partStart_end hM)
  have hy1_le : y1 ≤ L := (partStart_mono hby).trans_eq (partStart_end hM)
  let sStep : ℕ → ℕ := fun j => t₀ + 4 * j
  let Vall_pt : Labels := V.image sitePoint
  let Vpt : ℕ → Labels := fun j => (growRegion d V P (sStep j)).image sitePoint
  have hV_rect : ∀ p : Point, p ∈ Vall_pt ↔ x0 ≤ p.1 ∧ p.1 < x1 ∧ y0 ≤ p.2 ∧ p.2 < y1 := by
    intro p; simp only [Vall_pt, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (mem_cellRect_iff (by omega) hL hbx hby x).mp hx
    · intro hp
      refine ⟨(⟨p.1, by omega⟩, ⟨p.2, by omega⟩),
        (mem_cellRect_iff (by omega) hL hbx hby _).mpr hp, rfl⟩
  have hreg_mono : ∀ s₁ s₂, s₁ ≤ s₂ → growRegion d V P s₁ ⊆ growRegion d V P s₂ := by
    intro s₁ s₂ hle x hx
    obtain ⟨hxV, hxd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxV, fun p hp => by have := hxd p hp; omega⟩
  have hVpt_sub_all : ∀ j, Vpt j ⊆ Vall_pt := fun j =>
    image_subset_image (filter_subset _ _)
  have hVpt_mono : ∀ j, Vpt j ⊆ Vpt (j + 1) := fun j =>
    image_subset_image (hreg_mono _ _ (by dsimp [sStep]; omega))
  -- Shell size bound for `(Vpt (j + 1) \ Vpt j).card`
  have hshell_step : ∀ j < groups, (Vpt (j + 1) \ Vpt j).card ≤ 2800 * b * d := by
    intro j hj
    have hcard_eq : (Vpt (j + 1) \ Vpt j).card =
        (growRegion d V P (sStep (j + 1)) \ growRegion d V P (sStep j)).card := by
      rw [Finset.card_sdiff (hVpt_mono j),
        Finset.card_sdiff (hreg_mono _ _ (by dsimp [sStep]; omega)),
        card_image_of_injective _ sitePoint_injective,
        card_image_of_injective _ sitePoint_injective]
    rw [hcard_eq]
    have hsub : growRegion d V P (sStep (j + 1)) \ growRegion d V P (sStep j) ⊆
        V.filter fun x => (∃ p ∈ P, siteDist x p < (d - sStep (j + 1) + 1) + 4) ∧
          (∀ p ∈ P, d - sStep (j + 1) + 1 ≤ siteDist x p) := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
      obtain ⟨hxV, h1d⟩ := mem_filter.mp h1
      have h2d : ¬ ∀ p ∈ P, d < siteDist x p + sStep j := fun h => h2 (mem_filter.mpr ⟨hxV, h⟩)
      push_neg at h2d
      obtain ⟨p, hp, hpd⟩ := h2d
      have hle : sStep (j + 1) ≤ d := by dsimp [sStep, groups, t₀] at hj ⊢; omega
      refine mem_filter.mpr ⟨hxV, ⟨p, hp, ?_⟩, fun q hq => ?_⟩
      · dsimp [sStep] at hpd hle ⊢; omega
      · have := h1d q hq; omega
    exact (card_le_card hsub).trans
      (nearBdy_shell_card_le (by omega) hL hax hay hbx hby occ hocc
        (d - sStep (j + 1) + 1) 4 (by omega) (by omega))
  -- Build each `Round (Vpt j)`
  let mkRound : ∀ j, j < groups → Round (Vpt j) := fun j hj =>
    let xs := (Vpt (j + 1) \ Vpt j).toList
    let lg := (termEdgesRange L d V P (sStep j) (sStep (j + 1))).map ptEdge
    let E := lg.toFinset.filter fun e => e.1 ∈ Vpt j ∧ e.2 ∈ Vpt j
    let roots := (Vpt j).filter fun p => p = (x0, y0) ∨ ∃ q ∈ Vall_pt \ Vpt j, side p q
    have hs4 : sStep j + 4 ≤ d := by dsimp [sStep, groups, t₀] at hj ⊢; omega
    have hs_eq : sStep (j + 1) = sStep j + 4 := by dsimp [sStep]; ring
    { xs := xs
      E := E
      roots := roots
      g := lg.length
      e := listEdgeFn lg
      span := spans_of_corner_bdy Vall_pt (Vpt j) (hVpt_sub_all j) hV_rect E (by
        intro p hp q hq hpq hside
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
        obtain ⟨hxV, hxd⟩ := mem_filter.mp hx
        obtain ⟨hyV, hyd⟩ := mem_filter.mp hy
        have hxy : x ≠ y := fun h => hpq (congrArg sitePoint h)
        rcases termEdgesRange_covers_four hs4 V P hxV hyV hxy hside hxd hyd with hm | hm
        · left; refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,
            mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩
          exact List.mem_map.mpr ⟨(x, y), hs_eq ▸ hm, rfl⟩
        · right; refine mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,
            mem_image_of_mem _ hy, mem_image_of_mem _ hx⟩
          exact List.mem_map.mpr ⟨(y, x), hs_eq ▸ hm, rfl⟩)
      fresh := fun p hp => by
        obtain ⟨_, h1, h2⟩ := mem_filter.mp hp
        exact ⟨fun h => (mem_sdiff.mp (mem_toList.mp h)).2 h1,
          fun h => (mem_sdiff.mp (mem_toList.mp h)).2 h2⟩
      cover := fun p hp => by
        have hpm := List.mem_toFinset.mp (mem_filter.mp hp).1
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpm
        exact ⟨k, hk, by simp [listEdgeFn, List.getElem?_eq_getElem hk]⟩
      degree := fun p => by
        refine (incident_pt_termEdges_le (a := sStep j) (b := sStep (j + 1)) (by omega) V P E
          (fun e he => List.mem_toFinset.mp (mem_filter.mp he).1) p).trans (by omega) }
  let law : ℕ → SwapLaw := fun j =>
    Nat.recOn j (fun f => grow (Vpt 0).toList f ∅) fun k prev =>
      if h : k < groups then extendLaw (mkRound k h) prev else prev
  -- Inductively prove `Generated (Vpt j) (law j)` and exact identity with `termEdgesRange`
  have hgen_eq : ∀ j ≤ groups, Generated (Vpt j) (law j) ∧
      ∀ f : TestFn, law j f = grow (Vpt j).toList
        (propagate (listEdgeFn ((termEdgesRange L d V P t₀ (sStep j)).map ptEdge))
          ((termEdgesRange L d V P t₀ (sStep j)).map ptEdge).length f) ∅ := by
    intro j; induction j with
    | zero =>
      intro _
      have hg : Generated (∅ ∪ (Vpt 0)) (fun f => grow (Vpt 0).toList f ∅) := by
        simpa [Finset.toList_toFinset] using
          generated_grow Generated.start (Vpt 0).toList (nodup_toList _) (fun _ _ => not_mem_empty _)
      rw [empty_union] at hg
      refine ⟨hg, fun f => ?_⟩
      simp [law, sStep, termEdgesRange, allGatesRange, propagate]
    | succ k ih =>
      intro hk
      have hkt : k < groups := by omega
      obtain ⟨hgk, heqk⟩ := ih hkt.le
      have hlaw : law (k + 1) = extendLaw (mkRound k hkt) (law k) := dif_pos hkt
      have hgen1 : Generated (Vpt k ∪ (Vpt (k + 1) \ Vpt k))
          (fun f => law k (grow (Vpt (k + 1) \ Vpt k).toList f)) := by
        simpa [Finset.toList_toFinset] using
          generated_grow hgk (Vpt (k + 1) \ Vpt k).toList (nodup_toList _)
            (fun _ hx => (mem_sdiff.mp (mem_toList.mp hx)).2)
      rw [union_sdiff_of_subset (hVpt_mono k)] at hgen1
      have hgen2 := generated_propagate hgen1 (mkRound k hkt).e (mkRound k hkt).g (by
        intro idx hidx
        have hmem : (mkRound k hkt).e idx ∈
            (termEdgesRange L d V P (sStep k) (sStep (k + 1))).map ptEdge := by
          dsimp [mkRound, listEdgeFn]
          rw [List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
        obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hmem
        obtain ⟨t', _, htl, hms, h1, h2, h3⟩ :=
          (mem_termEdgesRange_iff (by dsimp [sStep, groups, t₀] at hkt ⊢; omega) V P e0).mp he0
        rw [← heq]
        refine ⟨mem_image_of_mem _ (mem_filter.mpr ⟨h1, fun p hp => by have := (h3 p hp).1; omega⟩),
          mem_image_of_mem _ (mem_filter.mpr ⟨h2, fun p hp => by have := (h3 p hp).2; omega⟩),
          fun h => (matchingSet_proper _ hms).1 (sitePoint_injective h)⟩)
      change Generated (Vpt (k + 1)) (extendLaw (mkRound k hkt) (law k)) at hgen2
      rw [← hlaw] at hgen2
      refine ⟨hgen2, fun f => ?_⟩
      rw [hlaw, extendLaw, heqk]
      dsimp only [mkRound]
      rw [propagate_comm_grow _ _ (Vpt (k + 1) \ Vpt k).toList (by
        intro idx hidx
        have hmem := List.getElem_mem hidx
        obtain ⟨e0, he0, heq⟩ := List.mem_map.mp hmem
        obtain ⟨t', _, htl, _, h1, h2, h3⟩ :=
          (mem_termEdgesRange_iff (by dsimp [sStep, groups, t₀] at hkt ⊢; omega) V P e0).mp he0
        have heq' : listEdgeFn ((termEdgesRange L d V P t₀ (sStep k)).map ptEdge) idx = ptEdge e0 := by
          simp [listEdgeFn, List.getElem?_eq_getElem hidx, heq]
        rw [heq']
        exact ⟨fun h => (mem_sdiff.mp (mem_toList.mp h)).2 (mem_image_of_mem _
            (mem_filter.mpr ⟨h1, fun p hp => by have := (h3 p hp).1; omega⟩)),
          fun h => (mem_sdiff.mp (mem_toList.mp h)).2 (mem_image_of_mem _
            (mem_filter.mpr ⟨h2, fun p hp => by have := (h3 p hp).2; omega⟩))⟩)]
      rw [← propagate_append, ← List.map_append,
        ← termEdgesRange_append L d V P (a := t₀) (b := sStep k) (c := sStep (k + 1))
          (by dsimp [sStep]; omega) (by dsimp [sStep]; omega),
        ← grow_sdiff_eq (Vpt k) (Vpt (k + 1)) (hVpt_mono k)]
  have hlog54_pos : 0 < log (5 / 4 : ℝ) := log_pos (by norm_num)
  have hlog54_le : log (5 / 4 : ℝ) ≤ 1 / 4 := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)]
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 := by
    dsimp [α]; rw [div_le_one (by linarith)]; linarith
  have hscale : α * t = log (5 / 4) / 8 := div_mul_cancel₀ _ (by linarith)
  have hV_card : V.card ≤ (120 * d * K) ^ 2 :=
    cellRect_card_le_of_side (by omega) hL hax hay hbx hby hxs hys
  refine ⟨{
    α := α, B := B, t := t, initial := initial, extra := extra, groups := groups
    V := Vpt, law := law
    alpha_pos := hα_pos, alpha_le := hα_le, scale := hscale
    initial_nn := by positivity
    overhead_nn := by positivity
    first := by
      dsimp [law]
      have h1 : grow (Vpt 0).toList (fun _ => 1) ∅ ≤ (4 / 3 : ℝ) ^ (Vpt 0).toList.length * 1 :=
        grow_le_pow_const _ _ 1 (fun _ => le_rfl)
      rw [mul_one, length_toList] at h1
      apply h1.trans
      rw [show (4 / 3 : ℝ) = exp (log (4 / 3)) from (exp_log (by norm_num)).symm,
        ← exp_nat_mul, exp_le_exp]
      have hc : (Vpt 0).card ≤ (120 * d * K) ^ 2 :=
        (card_le_card (hVpt_sub_all 0)).trans ((card_image_le).trans hV_card)
      have hcr : ((Vpt 0).card : ℝ) ≤ initial := by dsimp only [initial]; exact_mod_cast hc
      nlinarith [log_four_thirds_le_one, show (0 : ℝ) ≤ (Vpt 0).card from Nat.cast_nonneg _]
    rounds := fun j hj => by
      refine ⟨(hgen_eq j hj.le).1, mkRound j hj, ?_, dif_pos hj⟩
      dsimp only [roundCost, mkRound]
      have hxs_le : ((Vpt (j + 1) \ Vpt j).toList.length : ℝ) ≤ 2800 * b * d := by
        rw [length_toList]; exact_mod_cast hshell_step j hj
      have hroots_le : (((Vpt j).filter fun p => p = (x0, y0) ∨ ∃ q ∈ Vall_pt \ Vpt j, side p q).card : ℝ) ≤
          1 + 2800 * b * d := by
        let R0 := (Vpt j).filter fun p => p = (x0, y0) ∨ ∃ q ∈ Vall_pt \ Vpt j, side p q
        let R1 := R0.erase (x0, y0)
        have hc1 : R0.card ≤ 1 + R1.card := by
          dsimp only [R1]
          by_cases h0 : (x0, y0) ∈ R0
          · have := card_erase_add_one h0; omega
          · rw [erase_eq_of_not_mem h0]; omega
        have hsj_pos : 1 ≤ sStep j := by dsimp [sStep, t₀]; omega
        have hsj_le : sStep j ≤ d := by dsimp [sStep, groups, t₀] at hj ⊢; omega
        let sh := V.filter fun x => (∃ p ∈ P, siteDist x p < (d + 1 - sStep j) + 1) ∧
          (∀ p ∈ P, d + 1 - sStep j ≤ siteDist x p)
        have hR1_sub : R1 ⊆ sh.image sitePoint := by
          intro p hp
          obtain ⟨hne0, hpR⟩ := mem_erase.mp hp
          obtain ⟨hpV, rfl | ⟨q, hq, hside⟩⟩ := mem_filter.mp hpR
          · exact absurd rfl hne0
          · obtain ⟨x, hx, rfl⟩ := mem_image.mp hpV
            obtain ⟨hxV, hxd⟩ := mem_filter.mp hx
            obtain ⟨hqV, hqn⟩ := mem_sdiff.mp hq
            obtain ⟨y, hyV, rfl⟩ := mem_image.mp hqV
            have hyn : ¬ ∀ a ∈ P, d < siteDist y a + sStep j :=
              fun h => hqn (mem_image_of_mem _ (mem_filter.mpr ⟨hyV, h⟩))
            push_neg at hyn
            obtain ⟨a, haP, had⟩ := hyn
            have hxy_d : siteDist x y ≤ 1 := by
              by_cases hxy : x = y
              · rw [hxy, siteDist_self]; omega
              · exact (siteDist_of_pt_side hxy hside).le
            have htri := siteDist_triangle x y a
            exact mem_image_of_mem _ (mem_filter.mpr ⟨hxV, ⟨a, haP, by omega⟩,
              fun p' hp' => by have := hxd p' hp'; omega⟩)
        have hR1_card : R1.card ≤ 2800 * b * d :=
          ((card_le_card hR1_sub).trans card_image_le).trans
            (nearBdy_shell_card_le (by omega) hL hax hay hbx hby occ hocc
              (d + 1 - sStep j) 1 (by omega) (by omega))
        exact_mod_cast (hc1.trans (Nat.add_le_add_left hR1_card 1))
      have hE_le : ((((termEdgesRange L d V P (sStep j) (sStep (j + 1))).map ptEdge).toFinset.filter
          fun e => e.1 ∈ Vpt j ∧ e.2 ∈ Vpt j).card : ℝ) ≤ 2 * ((120 * d * K : ℕ) : ℝ) ^ 2 := by
        let E' := ((termEdgesRange L d V P (sStep j) (sStep (j + 1))).map ptEdge).toFinset.filter
          fun e => e.1 ∈ Vpt j ∧ e.2 ∈ Vpt j
        have hEc : E'.card ≤ 2 * (Vpt j).card := card_edges_le_two_mul
          (fun e he => by
            obtain ⟨hm, h1, h2⟩ := mem_filter.mp he
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
            obtain ⟨_, _, _, hms, _⟩ := (mem_termEdgesRange_iff (by dsimp [sStep, groups, t₀] at hj ⊢; omega) V P e0).mp he0
            exact ⟨h1, h2, fun h => (matchingSet_proper _ hms).1 (sitePoint_injective h)⟩)
          (fun p => (incident_pt_termEdges_le (by dsimp [sStep, groups, t₀] at hj ⊢; omega) V P E'
            (fun e he => List.mem_toFinset.mp (mem_filter.mp he).1) p).trans (by dsimp [sStep]; omega))
        have hVc : (Vpt j).card ≤ (120 * d * K) ^ 2 :=
          (card_le_card (hVpt_sub_all j)).trans (card_image_le.trans hV_card)
        exact_mod_cast (hEc.trans (Nat.mul_le_mul_left 2 hVc))
      have hE_exp : ((((termEdgesRange L d V P (sStep j) (sStep (j + 1))).map ptEdge).toFinset.filter
          fun e => e.1 ∈ Vpt j ∧ e.2 ∈ Vpt j).card : ℝ) * exp (-t) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hE_le (exp_pos _).le).trans ht_exp
      have hxs_t : ((Vpt (j + 1) \ Vpt j).toList.length : ℝ) * log (4 / 3) ≤ 2800 * b * d :=
        (mul_le_mul_of_nonneg_left log_four_thirds_le_one (Nat.cast_nonneg _)).trans
          (by linarith)
      have hr_t : α * (((Vpt j).filter fun p => p = (x0, y0) ∨ ∃ q ∈ Vall_pt \ Vpt j, side p q).card : ℝ) ≤
          2800 * b * d + α := by
        have hbd_nn : (0 : ℝ) ≤ 2800 * b * d := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hroots_le hα_pos.le]
      dsimp only [B]
      nlinarith [mul_le_mul_of_nonneg_left hE_exp hα_pos.le]
    terminal := by
      -- Bound `Z` by time reversal onto `↥V`, then rewrite via `grow`/`propagate`
      let late := termEdgesRange L d V P t₀ d
      have hlate_inV : ∀ e ∈ late, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2 := by
        intro e he
        obtain ⟨_, _, _, hms, h1, h2, _⟩ := (mem_termEdgesRange_iff le_rfl V P e).mp he
        exact ⟨h1, h2, (matchingSet_proper _ hms).1⟩
      let lateV : List (↥V × ↥V) := late.attach.map fun ⟨e, he⟩ =>
        (⟨e.1, (hlate_inV e he).1⟩, ⟨e.2, (hlate_inV e he).2.1⟩)
      have hlateV_map : lateV.map (fun e => (e.1.1, e.2.1)) = late := by
        simp [lateV, List.map_map, Function.comp_def, List.attach_map_subtype_val]
      have hlateV_len : lateV.length = lateLen := by simp [lateV, late, lateLen]
      let UV : Finset ↥V := U.preimage Subtype.val Subtype.val_injective.injOn
      have hUV_img : UV.image Subtype.val = U := by
        ext x; simp only [UV, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, ha⟩ => ha, fun hx => ⟨hUV hx, hx⟩⟩
      have hZ_eq : Z = ∑ S : Finset ↥V,
          swapFlow UV (fun j => lateV.reverse[j]?) lateV.length S := by
        have hfull : rectTermEdges L d V P = termEdgesRange L d V P 0 t₀ ++ late := by
          rw [← termEdgesRange_zero_d, termEdgesRange_append L d V P (Nat.zero_le _) (Nat.div_le_self d 2)]
        have hcongr : ∀ S : Finset (Site L),
            swapFlow U (rectHeisSeq L d V P) lateLen S =
            swapFlow (UV.image Subtype.val)
              (fun j => (lateV.reverse.map fun p => (p.1.1, p.2.1))[j]?) lateV.reverse.length S := by
          intro S; rw [hUV_img, List.length_reverse, hlateV_len]
          refine swapFlow_congr U _ _ _ (fun j hj => ?_) S
          have hrm : lateV.reverse.map (fun p : ↥V × ↥V => (p.1.1, p.2.1)) = late.reverse :=
            by rw [List.map_reverse, hlateV_map]
          rw [rectHeisSeq, hfull, List.reverse_append,
            List.getElem?_append_left (by simpa [late, lateLen] using hj), hrm]
        have h1 : Z = ∑ S ∈ V.powerset, swapFlow U (rectHeisSeq L d V P) lateLen S := by
          symm; refine Finset.sum_subset (subset_univ _) fun S _ hS => ?_
          rw [hcongr S, swapFlow_image_val, dif_neg (fun h => hS (mem_powerset.mpr h))]
        rw [h1, sum_congr rfl fun S hS => by
          rw [hcongr S, swapFlow_image_val, dif_pos (mem_powerset.mp hS)]]
        refine Finset.sum_nbij' (fun S => S.preimage Subtype.val Subtype.val_injective.injOn)
          (Finset.image Subtype.val) (fun _ _ => mem_univ _)
          (fun T _ => mem_powerset.mpr fun x hx => by obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact a.2)
          (fun S hS => by
            ext x; simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
            exact ⟨fun ⟨_, ha⟩ => ha, fun hx => ⟨mem_powerset.mp hS hx, hx⟩⟩)
          (fun T _ => by ext a; simp)
          (fun _ _ => by simp [List.length_reverse])
      have hZ_rev : Z ≤ ∑ S : Finset ↥V, swapFlow (univ : Finset ↥V) (fun j => lateV[j]?) lateV.length S := by
        rw [hZ_eq]
        exact total_swapFlow_le_reverse UV lateV fun e he => by
          simp only [lateV, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
          obtain ⟨e0, he0, rfl⟩ := he
          exact fun h => (hlate_inV e0 he0).2.2 (congrArg Subtype.val h)
      have hgp := swapFlow_univ_eq_grow_propagate V lateV (fun _ => 1)
      have hZ_gp : Z ≤ grow Vall_pt.toList
          (propagate (listEdgeFn (late.map ptEdge)) (late.map ptEdge).length (fun _ => 1)) ∅ := by
        apply hZ_rev.trans; apply le_of_eq
        have hmap : lateV.map (fun e : ↥V × ↥V => ptEdge (e.1.1, e.2.1)) = late.map ptEdge := by
          simp [lateV, List.map_map, Function.comp_def, List.attach_map_subtype_val]
        rw [← hmap]
        simpa only [mul_one, List.length_map] using hgp
      -- Split `late` at `sStep groups`
      have hsg_le : sStep groups ≤ d := by dsimp [sStep, groups, t₀]; omega
      let pref := (termEdgesRange L d V P t₀ (sStep groups)).map ptEdge
      let tail := (termEdgesRange L d V P (sStep groups) d).map ptEdge
      have hlate_split : late.map ptEdge = pref ++ tail := by
        dsimp [late, pref, tail]
        rw [← List.map_append, ← termEdgesRange_append L d V P (by dsimp [sStep]; omega) hsg_le]
      rw [hlate_split, propagate_append, grow_sdiff_eq (Vpt groups) Vall_pt (hVpt_sub_all groups)] at hZ_gp
      have hcomm : grow (Vall_pt \ Vpt groups).toList
            (propagate (listEdgeFn pref) pref.length (propagate (listEdgeFn tail) tail.length (fun _ => 1))) =
          propagate (listEdgeFn pref) pref.length
            (grow (Vall_pt \ Vpt groups).toList (propagate (listEdgeFn tail) tail.length (fun _ => 1))) :=
        (propagate_comm_grow _ _ _ (fun idx hidx => by
          obtain ⟨e0, he0, heq⟩ := List.mem_map.mp (List.getElem_mem hidx)
          obtain ⟨t', _, htl, _, h1, h2, h3⟩ := (mem_termEdgesRange_iff hsg_le V P e0).mp he0
          have heq' : listEdgeFn pref idx = ptEdge e0 := by
            simp [listEdgeFn, List.getElem?_eq_getElem hidx, heq]
          rw [heq']
          exact ⟨fun h => (mem_sdiff.mp (mem_toList.mp h)).2 (mem_image_of_mem _
              (mem_filter.mpr ⟨h1, fun p hp => by have := (h3 p hp).1; omega⟩)),
            fun h => (mem_sdiff.mp (mem_toList.mp h)).2 (mem_image_of_mem _
              (mem_filter.mpr ⟨h2, fun p hp => by have := (h3 p hp).2; omega⟩))⟩) _).symm
      rw [hcomm, ← (hgen_eq groups le_rfl).2] at hZ_gp
      apply hZ_gp.trans
      obtain ⟨a, ha_nn, ha_eq⟩ := generated_rep (hgen_eq groups le_rfl).1
      rw [ha_eq, ha_eq, Finset.mul_sum]
      apply sum_le_sum; intro S hS
      rw [mul_left_comm, mul_one]
      apply mul_le_mul_of_nonneg_left _ (ha_nn S hS)
      have htail_le : grow (Vall_pt \ Vpt groups).toList
            (propagate (listEdgeFn tail) tail.length (fun _ => 1)) S ≤
          (4 / 3 : ℝ) ^ (Vall_pt \ Vpt groups).toList.length * 1 :=
        grow_le_pow_const _ S 1 (propagate_le_const _ _ 1 zero_le_one (fun _ => le_rfl))
      rw [mul_one, length_toList] at htail_le
      apply htail_le.trans
      rw [show (4 / 3 : ℝ) = exp (log (4 / 3)) from (exp_log (by norm_num)).symm,
        ← exp_nat_mul, exp_le_exp]
      have hrem_card : (Vall_pt \ Vpt groups).card ≤ 2800 * b * d := by
        have hsub : Vall_pt \ Vpt groups ⊆ (V.filter fun x =>
            (∃ p ∈ P, siteDist x p < 0 + 4) ∧ (∀ p ∈ P, 0 ≤ siteDist x p)).image sitePoint := by
          intro p hp
          obtain ⟨hpV, hpn⟩ := mem_sdiff.mp hp
          obtain ⟨x, hxV, rfl⟩ := mem_image.mp hpV
          have hxn : ¬ ∀ q ∈ P, d < siteDist x q + sStep groups :=
            fun h => hpn (mem_image_of_mem _ (mem_filter.mpr ⟨hxV, h⟩))
          push_neg at hxn; obtain ⟨q, hqP, hqd⟩ := hxn
          exact mem_image_of_mem _ (mem_filter.mpr ⟨hxV,
            ⟨q, hqP, by dsimp [sStep, groups, t₀] at hqd ⊢; omega⟩, fun _ _ => Nat.zero_le _⟩)
        exact ((card_le_card hsub).trans card_image_le).trans
          (nearBdy_shell_card_le (by omega) hL hax hay hbx hby occ hocc 0 4 (by omega) (by omega))
      have hrr : ((Vall_pt \ Vpt groups).card : ℝ) ≤ extra := by dsimp only [extra]; exact_mod_cast hrem_card
      nlinarith [log_four_thirds_le_one, show (0 : ℝ) ≤ (Vall_pt \ Vpt groups).card from Nat.cast_nonneg _]
  }, rfl⟩

end
end FinalLayer.Repaired
