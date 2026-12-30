import Paper.ContourWalkLoop

/-!
# Rooting boundary arcs

An arc contributes two different directed starts, including when its
endpoints coincide at a concave corner. For short arcs on a straight
boundary one orientation has positive area. The axis is a function of
the starting vertex, so selecting it does not introduce a factor two.
-/
set_option autoImplicit false

namespace Paper.ContourWalk
open ContourSplit DepthCount DepthCount.Walk Finset

structure Crossing (m : Fin 4) (C : Finset Edge) (p q : Vertex) (e d : Dart)
    (l : List Dart) : Prop extends Walkable m l where
  route : Runs p l q
  support : edges l = C
  first : ∃ t, l = e :: t
  last : ∃ t, back l = d :: t

variable {m : Fin 4} {p q : Vertex} {e d : Dart} {l : List Dart} {k c : ℕ}
    {C : Finset Edge} {F : Finset Vertex} {E : Finset Dart} {f : Axis}

theorem Crossing.back (h : Crossing m C p q e d l) :
    Crossing m C q p d e (ContourWalk.back l) :=
  ⟨h.toWalkable.back,h.route.back,(edges_back l).trans h.support,h.last,
    by rw [back_back]; exact h.first⟩

theorem Crossing.length (h : Crossing m C p q e d l) : l.length = C.card :=
  h.toWalkable.card.symm.trans (congrArg Finset.card h.support)

theorem Crossing.positive (h : Crossing m C p q e d l) : 1 ≤ C.card := by
  rw [← h.length]
  obtain ⟨t,ht⟩ := h.first
  rw [ht,List.length_cons]
  omega

theorem Crossing.src (h : Crossing m C p q e d l) : e.1 = p := by
  obtain ⟨t,rfl⟩ := h.first
  exact (runs_cons.mp h.route).1

theorem Crossing.bond (h : Crossing m C p q e d l) : ContourWalk.bond e ∈ C := by
  rw [← h.support]
  obtain ⟨t,ht⟩ := h.first
  exact edge_mem (by simp [ht])

theorem Crossing.different (h : Crossing m C p q e d l) : e ≠ d := by
  intro he
  obtain ⟨t,ht⟩ := h.first
  obtain ⟨s,hs⟩ := h.last
  exact h.toWalkable.disjoint (a := e) (by simp [ht]) (by simp [he,hs])

theorem Crossing.entry (h : Crossing m C p q e d l) (hk : C.card = k) (he : e ∈ E) :
    ∃ x ∈ fromEdges m E k, Begins m (frame m) C e x := by
  obtain ⟨t,rfl⟩ := h.first
  exact fromEdges_entry h.toWalkable (h.src.symm ▸ h.route) h.support hk he

theorem Crossing.both_codes (h : Crossing m C p q e d l) (hk : C.card = k)
    (he : e ∈ E) (hd : d ∈ E) : 2 ≤ (codes m (frame m) (fromEdges m E k) C).card := by
  have ht : ({e,d} : Finset Dart).card = 2 := by simp [h.different]
  rw [← ht]
  apply codes_lower
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact h.entry hk he
  · exact h.back.entry hk hd

theorem Crossing.normal {b : Bool} (h : Crossing m C p q e d l)
    (hx : X b d.1 = X b d.2) : normalLast (word b l) = true := by
  obtain ⟨s,hs⟩ := h.last
  have ht := congrArg ContourWalk.back hs
  rw [back_back,back_cons] at ht
  have hw := h.toWalkable
  rw [ht] at hw ⊢
  exact word_normal_last hw hx.symm

theorem Crossing.min_length {b : Bool} (h : Crossing m C p q e d l) (hc : 867 ≤ c)
    (hy : Y b p = Y b q) (hs : above c C.card (signed p l q)) : 11 ≤ C.card := by
  have hv := (word_xy h.toWalkable h.route b).2
  rw [hy,sub_self] at hv
  have hl : (word b l).length = C.card := (word_length ..).trans h.length
  rw [← hl]
  refine arc_length hc hv ?_
  rw [hl,word_area h.toWalkable h.route hy]
  exact hs

theorem Crossing.short_codes (h : Crossing m C p q e d l) (hk : C.card = k)
    (hp : p ∈ F) (hy : Y (f p) p = Y (f p) q) (hx : X (f p) d.1 = X (f p) d.2)
    (hs : above c C.card (signed p l q)) :
    1 ≤ (codes m f (ordinary m f F c k) C).card := by
  have hw := word_mem h.toWalkable h.route (f p)
  rw [h.length,hk] at hw
  have hv := (word_xy h.toWalkable h.route (f p)).2
  rw [hy,sub_self] at hv
  have hm : word (f p) l ∈ arcSet (mode m (f p) p) c k := by
    refine mem_arcSet.mpr ⟨hw,hv,h.normal hx,?_⟩
    rw [word_area h.toWalkable h.route hy,← hk]
    exact cut_lt hs
  apply card_pos.mpr
  refine ⟨(p,word (f p) l),mem_codes.mpr ⟨?_,e,?_⟩⟩
  · exact mem_biUnion.mpr ⟨p,hp,mem_image_of_mem (Prod.mk p) hm⟩
  · obtain ⟨t,rfl⟩ := h.first
    exact Begins.of_route h.toWalkable h.route h.support

def Both (m : Fin 4) (E : Finset Dart) (C : Finset Edge) : Prop :=
  ∃ p q e d l, Crossing m C p q e d l ∧ e ∈ E ∧ d ∈ E

def Flat (m : Fin 4) (f : Axis) (F : Finset Vertex) (c : ℕ) (C : Finset Edge) : Prop :=
  ∃ p q e d l, Crossing m C p q e d l ∧ p ∈ F ∧
    Y (f p) p = Y (f p) q ∧ X (f p) d.1 = X (f p) d.2 ∧ above c C.card (signed p l q)

theorem orient_arc (h : Crossing m C p q e d l) (hp : p ∈ F) (hq : q ∈ F)
    (hf : f p = f q) (hy : Y (f p) p = Y (f p) q) (hx : X (f p) d.1 = X (f p) d.2)
    (hx' : X (f p) e.1 = X (f p) e.2) (hs : survives c C.card (signed p l q)) :
    Flat m f F c C := by
  rcases hs.either with h₁ | h₂
  · exact ⟨_,_,_,_,_,h,hp,hy,hx,h₁⟩
  · refine ⟨_,_,_,_,_,h.back,hq,?_,?_,?_⟩
    · rw [← hf]; exact hy.symm
    · rw [← hf]; exact hx'
    · rw [signed_back h.toWalkable hy]; exact h₂

variable {W : Finset FinalLayer.Point} {v : List Vertex} {A P J : ℕ} {θ : ℝ}

theorem Crossing.pair (h : Crossing m C p q e d l) (chart : ContourShape.Chart W A P J)
    (hs : C ⊆ internal W) (hp : ¬ interior W p) : e ∈ chart.pairs := by
  apply chart.pair_mem e.1 e.2
  · rw [h.src]
    exact hp
  · exact hs h.bond

theorem crossing_arc (chart : ContourShape.Chart W A P J)
    (h : C ∈ catalogue W m θ) (ha : Arc W C v) :
    ∃ e d, Crossing m C (start v) (finish v) e d (pairs v) ∧
      e ∈ chart.pairs ∧ d ∈ chart.pairs := by
  have hl : 1 ≤ (pairs v).length := by
    have := ha.two
    rw [pairs,List.length_zip,List.length_tail]
    omega
  have hn (l : List Dart) (ht : 1 ≤ l.length) : ∃ a s, l = a :: s := by
    cases l with
    | nil => contradiction
    | cons a s => exact ⟨a,s,rfl⟩
  obtain ⟨e,t,ht⟩ := hn _ hl
  obtain ⟨d,s,hs⟩ := hn (back (pairs v)) (by rw [back_length]; exact hl)
  have hc : Crossing m C (start v) (finish v) e d (pairs v) :=
    ⟨walkable_of_catalogue h ha.toTrace,runs_pairs v,ha.support,⟨t,ht⟩,⟨s,hs⟩⟩
  exact ⟨e,d,hc,hc.pair chart ha.shared ha.first,hc.back.pair chart ha.shared ha.last⟩

theorem both_arc (chart : ContourShape.Chart W A P J)
    (h : C ∈ catalogue W m θ) (ha : Arc W C v) : Both m chart.pairs C := by
  obtain ⟨e,d,hc,he,hd⟩ := crossing_arc chart h ha
  exact ⟨_,_,e,d,_,hc,he,hd⟩

theorem classify_arc (chart : ContourShape.Chart W A P J)
    (h : C ∈ catalogue W m θ) (ha : Arc W C v) (hk : C.card ≤ 56)
    (hs : straight W (start v) (finish v) → survives c C.card (ContourSplit.area v)) :
    Both m (chart.bad C.card) C ∨ Flat m chart.axis chart.F c C := by
  obtain ⟨e,d,hc,he,hd⟩ := crossing_arc chart h ha
  have ht := endpoint_distance hc.toWalkable hc.route
  rw [hc.length,← hc.src,← hc.back.src] at ht
  rcases chart.classify _ hk e.1 e.2 d.1 d.2 he hd ht.1 ht.2 with hbad | hflat
  · exact Or.inl ⟨_,_,_,_,_,hc,hbad⟩
  right
  rw [hc.src,hc.back.src] at hflat
  obtain ⟨hp,hq,hf,haxis,hst⟩ := hflat
  have hs' := hs hst
  rw [physical_area] at hs'
  refine orient_arc hc hp hq hf ?_ ?_ ?_ hs'
  · rcases haxis with ⟨hb,hy,_,_⟩ | ⟨hb,hy,_,_⟩ <;> rw [hb] <;> exact hy
  · rw [hc.back.src]
    rcases haxis with ⟨hb,_,_,hx⟩ | ⟨hb,_,_,hx⟩ <;> simp [X,hb,hx]
  · rw [hc.src]
    rcases haxis with ⟨hb,_,hx,_⟩ | ⟨hb,_,hx,_⟩ <;> simp [X,hb,hx]

end Paper.ContourWalk
