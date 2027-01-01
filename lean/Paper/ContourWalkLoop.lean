import Paper.ContourWalkCodes
import Paper.ContourShapeChart

/-!
# Multiplicities of rooted loops

Every legal edge touches an allowed column. Summing this fact around
a closed route counts each eligible start twice. For a long loop both
orientations of every edge are used, since the area test is dropped.
-/
set_option autoImplicit false

namespace Paper.ContourWalk
open ContourSplit DepthCount DepthCount.Walk Finset

variable {m : Fin 4} {p q : Vertex} {e : Dart} {l : List Dart} {k c : ℕ}
    {C : Finset Edge} {V : Finset Vertex}

def eligible (m : Fin 4) (l : List Dart) : List Dart :=
  l.filter fun e => decide (allowed m e.1)

def mark (m : Fin 4) (p : Vertex) : ℕ := if allowed m p then 1 else 0

theorem mark_sum (h : legal m e) : 1 ≤ mark m e.1 + mark m e.2 := by
  unfold mark
  rcases legal_either h with he | he <;> simp [he]

theorem eligible_length (m : Fin 4) (e : Dart) (l : List Dart) :
    (eligible m (e :: l)).length = mark m e.1 + (eligible m l).length := by
  by_cases h : allowed m e.1 <;> simp [eligible,mark,h,add_comm]

theorem eligible_aux (h : Walkable m l) (hr : Runs p l q) :
    l.length + mark m p ≤ 2 * (eligible m l).length + mark m q := by
  induction l generalizing p with
  | nil => rw [runs_nil] at hr; simp [hr,eligible]
  | cons e l ih =>
    obtain ⟨hp,ht⟩ := runs_cons.mp hr
    have hi := ih h.tail ht
    have hs := mark_sum h.head
    rw [List.length_cons,eligible_length,← hp]
    omega

theorem eligible_half (h : Walkable m l) (hr : Runs p l p) :
    l.length ≤ 2 * (eligible m l).toFinset.card := by
  have hn : (eligible m l).Nodup := (List.Nodup.of_map bond h.distinct).filter _
  rw [List.toFinset_card_of_nodup hn]
  exact Nat.le_of_add_le_add_right (eligible_aux h hr)

theorem reroot (h : Walkable m l) (hr : Runs p l p) (he : e ∈ l) :
    ∃ t, Walkable m (e :: t) ∧ Runs e.1 (e :: t) e.1 ∧ edges (e :: t) = edges l ∧
      integral false (e :: t) = integral false l := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp he
  obtain ⟨q,hs,hq⟩ := runs_append.mp hr
  have hp := (runs_cons.mp hq).1
  rw [← hp] at hs hq
  exact ⟨t ++ s,h.swap,hq.append hs,edges_swap s (e :: t),integral_swap false s (e :: t)⟩

structure Tour (m : Fin 4) (V : Finset Vertex) (C : Finset Edge) (l : List Dart) : Prop
    extends Walkable m l where
  closed : ∃ p, Runs p l p
  support : edges l = C
  inside : ∀ e ∈ l, e.1 ∈ V ∧ e.2 ∈ V

theorem Tour.back (h : Tour m V C l) : Tour m V C (ContourWalk.back l) := by
  obtain ⟨p,hp⟩ := h.closed
  refine ⟨h.toWalkable.back,⟨p,hp.back⟩,(edges_back l).trans h.support,?_⟩
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  exact (h.inside _ (List.mem_reverse.mp hd)).symm

theorem Tour.length (h : Tour m V C l) : l.length = C.card :=
  h.toWalkable.card.symm.trans (congrArg Finset.card h.support)

theorem Tour.even (h : Tour m V C l) : Even C.card := by
  obtain ⟨p,hp⟩ := h.closed
  obtain ⟨hx,hy⟩ := word_xy h.toWalkable hp false
  rw [sub_self] at hx hy
  simpa only [word_length,h.length] using loop_even hx hy

def above (c k : ℕ) (A : ℤ) : Prop := (c : ℝ)/1000 * k < (A : ℝ) * Real.log 2

theorem Tour.min_length (h : Tour m V C l) (hc : 867 ≤ c)
    (hs : above c C.card (integral false l)) : 22 ≤ C.card := by
  obtain ⟨p,hp⟩ := h.closed
  obtain ⟨hx,hy⟩ := word_xy h.toWalkable hp false
  rw [sub_self] at hx hy
  have hl : (word false l).length = C.card := (word_length ..).trans h.length
  rw [← hl]
  refine loop_length hc hx hy ?_
  rw [hl,word_loop_area h.toWalkable hp]
  exact hs

theorem Tour.short_codes (h : Tour m V C l) (hk : C.card = k)
    (hs : above c C.card (integral false l)) :
    k ≤ 2 * (codes m (frame m) (shortLoops V c k) C).card := by
  obtain ⟨p,hp⟩ := h.closed
  have hc := cut_lt hs
  have ha := eligible_half h.toWalkable hp
  rw [h.length,hk] at ha
  apply ha.trans
  apply Nat.mul_le_mul_left
  apply codes_lower
  intro e he
  obtain ⟨hl,hy⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
  have hv := (h.inside e hl).1
  obtain ⟨t,ht,hr,hs,hi⟩ := reroot h.toWalkable hp hl
  have hC := hs.trans h.support
  refine ⟨_,mem_product.mpr ⟨hv,?_⟩,Begins.of_route ht hr hC⟩
  have hb := word_mem ht hr (frame m e.1)
  have hmode : mode m (frame m e.1) e.1 = Kernel.horizontal :=
    mode_horizontal (of_decide_eq_true hy)
  have hlen : (e :: t).length = k := ht.card.symm.trans ((congrArg Finset.card hC).trans hk)
  rw [hmode,hlen] at hb
  obtain ⟨hx,hy⟩ := word_xy ht hr (frame m e.1)
  rw [sub_self] at hx hy
  rw [mem_loopSet]
  refine ⟨hb,hx,hy,?_⟩
  rw [word_loop_area ht hr,hi,← hk]
  exact hc

theorem Tour.long_entry (h : Tour m V C l) (hk : C.card = k) (he : e ∈ l) :
    ∃ x ∈ longLoops m V k, Begins m (frame m) C e x := by
  obtain ⟨p,hp⟩ := h.closed
  obtain ⟨t,ht,hr,hs,_⟩ := reroot h.toWalkable hp he
  exact longLoops_entry ht hr (hs.trans h.support) hk (h.inside e he).1

theorem Tour.long_codes (h : Tour m V C l) (hk : C.card = k) :
    2 * k ≤ (codes m (frame m) (longLoops m V k) C).card := by
  have hn : (l ++ ContourWalk.back l).Nodup := List.nodup_append.mpr
    ⟨List.Nodup.of_map bond h.distinct,List.Nodup.of_map bond h.back.distinct,
      h.toWalkable.disjoint⟩
  have ht : (l ++ ContourWalk.back l).toFinset.card = 2*k := by
    rw [List.toFinset_card_of_nodup hn,List.length_append,back_length,h.length,hk,two_mul]
  rw [← ht]
  apply codes_lower
  intro e he
  rcases List.mem_append.mp (List.mem_toFinset.mp he) with he | he
  · exact h.long_entry hk he
  · exact h.back.long_entry hk he

variable {W : Finset FinalLayer.Point} {v : List Vertex} {A P J : ℕ} {θ : ℝ}

theorem pairs_mem (he : e ∈ pairs v) : e.1 ∈ v ∧ e.2 ∈ v := by
  induction v with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => contradiction
    | cons b t =>
      change e ∈ (a,b) :: pairs (b :: t) at he
      rcases List.mem_cons.mp he with rfl | he
      · simp
      · obtain ⟨hx,hy⟩ := ih he
        exact ⟨List.mem_cons_of_mem _ hx,List.mem_cons_of_mem _ hy⟩

theorem tour_of_loop (chart : ContourShape.Chart W A P J) (h : C ∈ catalogue W m θ)
    (hl : Loop W C v) : Tour m chart.roots C (pairs v) := by
  have hr := runs_pairs v
  rw [hl.closed] at hr
  refine ⟨walkable_of_catalogue h hl.toTrace,⟨_,hr⟩,hl.support,?_⟩
  intro e he
  obtain ⟨hx,hy⟩ := pairs_mem he
  exact ⟨chart.root_mem _ (hl.inside _ hx),chart.root_mem _ (hl.inside _ hy)⟩

def survives (c k : ℕ) (A : ℤ) : Prop := (c : ℝ)/1000 * k < |(A : ℝ)| * Real.log 2

theorem survives.either {a : ℤ} (h : survives c k a) : above c k a ∨ above c k (-a) := by
  unfold survives at h
  unfold above
  cases le_total 0 (a : ℝ) with
  | inl hp => left; rwa [abs_of_nonneg hp] at h
  | inr hn => right; rw [Int.cast_neg]; rwa [abs_of_nonpos hn] at h

theorem orient_loop (chart : ContourShape.Chart W A P J) (h : C ∈ catalogue W m θ)
    (hl : Loop W C v) (hs : survives c C.card (ContourSplit.area v)) :
    ∃ t, Tour m chart.roots C t ∧ above c C.card (integral false t) := by
  have ht := tour_of_loop chart h hl
  rw [physical_area,hl.closed,signed_closed] at hs
  rcases hs.either with h₁ | h₂
  · exact ⟨_,ht,h₁⟩
  · exact ⟨_,ht.back,by rw [integral_back ht.toWalkable]; exact h₂⟩

end Paper.ContourWalk
