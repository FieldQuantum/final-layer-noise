import Paper.RouteContourPairing

/-!
# S11. Follow the fixed edge pairing until termination

The two ends have different roles while tracing. We choose a boundary end
first whenever possible, and prepend edges at the other end. If no
boundary end is present then the two open ends must pair up. In either
case the remaining edge set inherits precisely the same pairing.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit
open FinalLayer (Point)

noncomputable section

def support (l : List Vertex) : Finset Edge := (edgeList l).toFinset

def firstEdge (l : List Vertex) := (edgeList l).headD s((0,0),(0,0))
def lastEdge (l : List Vertex) := (edgeList l).getLastD s((0,0),(0,0))

/-- The middle incidence of every triple must be interior and paired. -/
inductive Follows (W : Finset Point) (p : Rule) : List Vertex → Prop
  | one (a b : Vertex) : Follows W p [a,b]
  | more {a b : Vertex} {t : List Vertex} (c : Vertex) :
      Follows W p (a :: b :: t) → interior W a → p a s(c,a) = s(a,b) →
        Follows W p (c :: a :: b :: t)

structure Trail (W : Finset Point) (l : List Vertex) : Prop where
  two : 2 ≤ l.length
  distinct : (edgeList l).Nodup
  shared : support l ⊆ internal W
  inner : ∀ v ∈ l.tail.dropLast, interior W v
  ends : (¬interior W (start l) ∧ ¬interior W (finish l)) ∨
    (interior W (start l) ∧ start l = finish l)

structure Routed (W : Finset Point) (p : Rule) (l : List Vertex) : Prop extends Trail W l where
  follows : Follows W p l
  stops : Complete W p (start l) (finish l) (firstEdge l) (lastEdge l)
  paired : Paired W p (support l)

variable {W : Finset Point} {p : Rule} {D : Finset Edge}
  {a b c : Vertex} {l : List Vertex}

theorem Follows.inner (h : Follows W p l) : ∀ v ∈ l.tail.dropLast, interior W v := by
  induction h with
  | one => simp
  | more _ _ ha _ ih =>
    simp only [List.tail_cons, List.dropLast_cons₂, List.forall_mem_cons]
    exact ⟨ha,ih⟩

theorem Trail.nonempty (h : Trail W l) : (support l).Nonempty := by
  rw [← card_pos,support,List.toFinset_card_of_nodup h.distinct,edgeList_length]
  have := h.two
  omega

theorem support_step (a b : Vertex) (l : List Vertex) :
    support (a :: b :: l) = insert s(a,b) (support (b :: l)) := by
  rw [support,edgeList_step,List.toFinset_cons]
  rfl

theorem first_mem (a b : Vertex) (l : List Vertex) :
    s(a,b) ∈ incident (support (a :: b :: l)) a :=
  mem_filter.mpr ⟨by rw [support_step]; exact mem_insert_self ..,Sym2.mem_mk_left _ _⟩

theorem last_mem (a b : Vertex) (l : List Vertex) :
    lastEdge (a :: b :: l) ∈ support (a :: b :: l) := by
  rw [support,List.mem_toFinset,lastEdge,edgeList_step]
  exact List.getLast_mem (by simp)

theorem last_prepend (a b c : Vertex) (l : List Vertex) :
    lastEdge (c :: a :: b :: l) = lastEdge (a :: b :: l) := by
  simp only [lastEdge,edgeList_step]
  rfl

/-- All the internal transitions follow the rule, and the two endpoints
either terminate on the boundary or use the final paired incidence. -/
theorem routed_of_stop (hp : Paired W p D)
    (hn : (edgeList (a :: b :: l)).Nodup)
    (hs : support (a :: b :: l) ⊆ D)
    (hr : Follows W p (a :: b :: l))
    (ht : Partial W p (support (a :: b :: l)) a (finish (a :: b :: l))
      s(a,b) (lastEdge (a :: b :: l)))
    (hc : Complete W p a (finish (a :: b :: l)) s(a,b) (lastEdge (a :: b :: l))) :
    Routed W p (a :: b :: l) := by
  have he : (¬interior W a ∧ ¬interior W (finish (a :: b :: l))) ∨
      (interior W a ∧ a = finish (a :: b :: l)) :=
    hc.imp_right fun h => ⟨h.1,h.2.1⟩
  refine ⟨⟨by simp,hn,hs.trans hp.shared,hr.inner,he⟩,hr,?_,
    ht.complete hp hs (first_mem _ _ _) (last_mem _ _ _) hc⟩
  rw [firstEdge,edgeList_step]
  exact hc

/-- The length bound counts available edges, without a bound on how
often a vertex can occur. -/
theorem continue_trail (hp : Paired W p D) (n : ℕ)
    (a b : Vertex) (l : List Vertex)
    (hbound : D.card + 1 < (a :: b :: l).length + n)
    (hn : (edgeList (a :: b :: l)).Nodup)
    (hs : support (a :: b :: l) ⊆ D)
    (hr : Follows W p (a :: b :: l))
    (ht : Partial W p (support (a :: b :: l)) a (finish (a :: b :: l))
      s(a,b) (lastEdge (a :: b :: l)))
    (ho : ¬(a = finish (a :: b :: l) ∧ s(a,b) = lastEdge (a :: b :: l)))
    (hb : ¬interior W (finish (a :: b :: l)) ∨ ∀ u v, s(u,v) ∈ D → interior W u) :
    ∃ t, Routed W p t ∧ support t ⊆ D := by
  induction n generalizing a b l with
  | zero =>
    have h := card_le_card hs
    rw [support,List.toFinset_card_of_nodup hn,edgeList_length] at h
    omega
  | succ n ih =>
    have he := first_mem a b l
    have hd := incident_mono hs he
    by_cases ha : interior W a
    · obtain ⟨hm,_,hback⟩ := hp.perfect a ha _ hd
      by_cases hu : p a s(a,b) ∈ support (a :: b :: l)
      · exact ⟨_,routed_of_stop hp hn hs hr ht
          (Or.inr ⟨ha,ht.meet hp hs ha he hu⟩),hs⟩
      obtain ⟨hf,hv⟩ := mem_filter.mp hm
      obtain ⟨c,hc⟩ := Sym2.mem_iff_exists.mp hv
      have heq : p a s(a,b) = s(c,a) := hc.trans Sym2.eq_swap
      rw [heq] at hu hf hback
      have hca := step_ne (internal_step (hp.shared hf))
      have hh := last_mem a b l
      apply ih c a (b :: l) _ _ _ (hr.more c ha hback) _ _ hb
      · simp only [List.length_cons] at hbound ⊢
        omega
      · rw [edgeList_step, List.nodup_cons]
        exact ⟨fun h => hu (List.mem_toFinset.mpr h),hn⟩
      · rw [support_step,insert_subset_iff]
        exact ⟨hf,hs⟩
      · rw [support_step,last_prepend]
        exact ht.step he ho hh hu hca heq hback
      · rw [last_prepend]
        exact fun h => hu (h.2.symm ▸ hh)
    · have ht' := hb.resolve_right (fun h => ha (h _ _ (mem_filter.mp hd).1))
      exact ⟨_,routed_of_stop hp hn hs hr ht (Or.inl ⟨ha,ht'⟩),hs⟩

theorem Paired.extract (hp : Paired W p D) (hne : D.Nonempty) :
    ∃ l, Routed W p l ∧ support l ⊆ D := by
  have hex : ∃ a b, s(a,b) ∈ D ∧ (¬interior W b ∨ ∀ u v, s(u,v) ∈ D → interior W u) := by
    by_cases hall : ∀ u v, s(u,v) ∈ D → interior W u
    · obtain ⟨e,he⟩ := hne
      induction e using Sym2.inductionOn with
      | _ a b => exact ⟨a,b,he,Or.inr hall⟩
    · push_neg at hall
      obtain ⟨a,b,he,ha⟩ := hall
      exact ⟨b,a,Sym2.eq_swap ▸ he,Or.inl ha⟩
  obtain ⟨a,b,he,hb⟩ := hex
  have hab := step_ne (internal_step (hp.shared he))
  apply continue_trail hp D.card a b [] _ _ _ (Follows.one a b) _ _ hb
  · simp; omega
  · simp [edgeList,pairs]
  · simp [support,edgeList,pairs,he]
  · simpa [support,edgeList,pairs,finish,lastEdge] using singleton_partial W p a b
  · exact fun h => hab h.1

end
end Paper.RouteContour
