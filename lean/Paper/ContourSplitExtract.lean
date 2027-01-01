import Paper.ContourSplitParity

/-!
# Extracting one simple contour

Start at a boundary vertex whenever the remaining edges touch the boundary.
At a new interior vertex the even degree condition supplies a continuation
different from the incoming edge. At a repeated vertex we take the cycle
between the two visits, allowing a boundary vertex as both ends. The length
of a trail is bounded by the number of distinct remaining edges.
-/

set_option autoImplicit false

namespace Paper.ContourSplit

open Finset
open FinalLayer (Point)

noncomputable section

variable {W : Finset Point} {C D : Finset Edge} {l : List Vertex} {a b c : Vertex}

theorem edgeList_length (l : List Vertex) : (edgeList l).length = l.length - 1 := by
  simp [edgeList, pairs, Nat.sub_le]

theorem Trace.card_edges (h : Trace C l) : C.card = l.length - 1 := by
  rw [← h.support, List.toFinset_card_of_nodup h.distinct, edgeList_length]

theorem Contour.nonempty (h : Contour W C) : C.Nonempty := by
  obtain ⟨l,hl⟩ := h
  have ht : Trace C l := hl.elim Loop.toTrace Arc.toTrace
  rw [← card_pos, ht.card_edges]
  have := ht.two
  omega

theorem edgeList_mem (h : s(a,b) ∈ edgeList l) : a ∈ l ∧ b ∈ l := by
  induction l with
  | nil => simp [edgeList, pairs] at h
  | cons x xs ih =>
    cases xs with
    | nil => simp [edgeList, pairs] at h
    | cons y ys =>
      rw [edgeList_step, List.mem_cons] at h
      rcases h with he | hm
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih hm).1,List.mem_cons_of_mem _ (ih hm).2⟩

theorem edgeList_join (xs ys : List Vertex) (a : Vertex) :
    edgeList (xs ++ a :: ys) = edgeList (xs ++ [a]) ++ edgeList (a :: ys) := by
  induction xs with
  | nil => simp [edgeList,pairs]
  | cons x xs ih =>
    cases xs with
    | nil => simp [edgeList_step,edgeList,pairs]
    | cons y xs =>
      simp only [List.cons_append, edgeList_step, List.cons_append] at ih ⊢
      rw [ih]

theorem chain_of_internal (h : (edgeList l).toFinset ⊆ internal W) : List.Chain' step l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      rw [edgeList_step, List.toFinset_cons, insert_subset_iff] at h
      exact List.chain'_cons.mpr ⟨internal_step h.1,ih h.2⟩

private theorem fresh (ha : a ∉ b :: l) (hc : c ≠ b) :
    s(c,a) ∉ edgeList (a :: b :: l) := by
  rw [edgeList_step, List.mem_cons]
  rintro (he | hm)
  · rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,_⟩
    · exact hc (h₁.trans h₂)
    · exact hc h₁
  · exact ha (edgeList_mem hm).2

private theorem closed_piece (hd : D ⊆ internal W) {t : List Vertex}
    (hn : (t ++ [c]).Nodup)
    (he : (edgeList (c :: (t ++ [c]))).Nodup)
    (hs : (edgeList (c :: (t ++ [c]))).toFinset ⊆ D)
    (hi : ∀ v ∈ t, interior W v) :
    ∃ C ⊆ D, Contour W C := by
  let l := c :: (t ++ [c])
  have hl : finish l = c := List.getLastD_concat (l := c :: t)
  have ht : Trace (edgeList l).toFinset l := by
    refine ⟨by simp [l],chain_of_internal (hs.trans hd),hn,?_,he,rfl⟩
    have hn' := List.nodup_append_comm.mp hn
    change ((c :: t) ++ [c]).dropLast.Nodup
    rw [List.dropLast_append_cons]
    simpa using hn'
  refine ⟨_,hs,l,?_⟩
  by_cases hc : interior W c
  · left
    refine ⟨ht,hl,?_,hs.trans hd⟩
    intro v hv
    simp only [l,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact hc
    · exact hi _ hv
    · exact hc
  · right
    exact ⟨ht,hc,by rw [hl]; exact hc,by simpa [l] using hi,hs.trans hd⟩

private theorem grow (hd : D ⊆ internal W) (hb : Balanced W D) (n : ℕ)
    (a b : Vertex) (l : List Vertex)
    (hbound : D.card + 1 < (a :: b :: l).length + n)
    (hn : (a :: b :: l).Nodup)
    (he : (edgeList (a :: b :: l)).Nodup)
    (hs : (edgeList (a :: b :: l)).toFinset ⊆ D)
    (hi : ∀ v ∈ (b :: l).dropLast, interior W v)
    (ht : ¬interior W (finish (a :: b :: l)) ∨ ∀ u v, s(u,v) ∈ D → interior W u) :
    ∃ C ⊆ D, Contour W C := by
  induction n generalizing a b l with
  | zero =>
    have hc := card_le_card hs
    rw [List.toFinset_card_of_nodup he, edgeList_length] at hc
    omega
  | succ n ih =>
    have hab : s(a,b) ∈ D := hs (by simp [edgeList_step])
    by_cases ha : interior W a
    · obtain ⟨c,hc,hne⟩ := hb.extend ha hab
      have hed : (edgeList (c :: a :: b :: l)).Nodup := by
        rw [edgeList_step,List.nodup_cons]
        exact ⟨fresh (List.nodup_cons.mp hn).1 hne,he⟩
      have hsd : (edgeList (c :: a :: b :: l)).toFinset ⊆ D := by
        rw [edgeList_step,List.toFinset_cons,insert_subset_iff]
        exact ⟨hc,hs⟩
      have hid : ∀ v ∈ (a :: b :: l).dropLast, interior W v := by
        simp only [List.dropLast_cons₂,List.forall_mem_cons]
        exact ⟨ha,hi⟩
      by_cases hm : c ∈ a :: b :: l
      · obtain ⟨t,u,h⟩ := List.append_of_mem hm
        rw [h] at hn hid hed hsd
        have hcut : edgeList (c :: (t ++ c :: u)) =
            edgeList (c :: (t ++ [c])) ++ edgeList (c :: u) :=
          edgeList_join (c :: t) u c
        rw [hcut] at hed hsd
        rw [List.dropLast_append_cons] at hid
        have ht' : (t ++ [c]).Nodup :=
          List.Nodup.of_append_left (l₂ := u) (by simpa using hn)
        apply closed_piece hd ht' hed.of_append_left
        · exact fun _ hm => hsd (List.mem_toFinset.mpr
            (List.mem_append_left _ (List.mem_toFinset.mp hm)))
        · exact fun v hv => hid v (List.mem_append_left _ hv)
      · apply ih c a (b :: l) _ (List.nodup_cons.mpr ⟨hm,hn⟩) hed hsd hid
        · exact ht
        · simp only [List.length_cons] at hbound ⊢
          omega
    · have ht' : ¬interior W (finish (a :: b :: l)) :=
        ht.resolve_right (fun h => ha (h _ _ hab))
      exact ⟨_,hs,_,.inr ⟨⟨by simp,chain_of_internal (hs.trans hd),
        (List.nodup_cons.mp hn).2,hn.sublist (List.dropLast_sublist _),he,rfl⟩,ha,
        ht',hi,hs.trans hd⟩⟩

theorem extract_contour (hd : D ⊆ internal W) (hb : Balanced W D) (hne : D.Nonempty) :
    ∃ C ⊆ D, Contour W C := by
  have hex : ∃ a b, s(a,b) ∈ D ∧ (¬interior W b ∨ ∀ u v, s(u,v) ∈ D → interior W u) := by
    by_cases hall : ∀ u v, s(u,v) ∈ D → interior W u
    · obtain ⟨d,hd'⟩ := hne
      induction d using Sym2.inductionOn with
      | _ a b => exact ⟨a,b,hd',.inr hall⟩
    · push_neg at hall
      obtain ⟨u,v,he,hu⟩ := hall
      exact ⟨v,u,Sym2.eq_swap ▸ he,.inl hu⟩
  obtain ⟨a,b,he,ht⟩ := hex
  have hne' := step_ne (internal_step (hd he))
  exact grow hd hb D.card a b [] (by simp; omega) (by simp [hne'])
    (by simp [edgeList,pairs]) (by simp [edgeList,pairs,he]) (by simp) ht

end

end Paper.ContourSplit
