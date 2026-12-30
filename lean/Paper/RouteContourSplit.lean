import Paper.RouteContourTrace

/-!
# S11. Split simple loops off a trail at repeated vertices

Only the initial list has to respect the fixed pairing. Cutting out a loop
can change how the two remaining edges at the cut vertex are connected.
In the search for a repetition we omit the final vertex. A trail can thus
become a simple arc even when both ends are the same boundary vertex.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit
open FinalLayer (Point)

noncomputable section

variable {W : Finset Point} {a b v : Vertex} {l x y z : List Vertex}
  {C D : Finset Edge} {F G : Finset (Finset Edge)}

/-- An explicit record of successive cuts, one simple interior loop per cut. -/
inductive Splits (W : Finset Point) : List Vertex → Finset (Finset Edge) → Prop
  | simple {l : List Vertex} (h : Loop W (support l) l ∨ Arc W (support l) l) :
      Splits W l {support l}
  | cut {x y z : List Vertex} {v : Vertex} {F : Finset (Finset Edge)}
      (inner : Loop W (support (v :: (y ++ [v]))) (v :: (y ++ [v])))
      (rest : Splits W (x ++ v :: z) F) :
      Splits W (x ++ v :: (y ++ v :: z)) (insert (support (v :: (y ++ [v]))) F)

/-- A repetition with a simple segment between its two occurrences. -/
theorem repeated (h : ¬l.Nodup) :
    ∃ x v y z, l = x ++ v :: (y ++ v :: z) ∧ (v :: y).Nodup := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases hn : l.Nodup
    · have ha : a ∈ l := by simpa [hn] using h
      obtain ⟨y,z,rfl⟩ := List.append_of_mem ha
      have hs : (y ++ [a]).Nodup :=
        List.Nodup.of_append_left (l₂ := z) (by simpa using hn)
      exact ⟨[],a,y,z,rfl,by simpa using List.nodup_append_comm.mp hs⟩
    · obtain ⟨x,v,y,z,he,hs⟩ := ih hn
      exact ⟨a :: x,v,y,z,by rw [he]; rfl,hs⟩

theorem cut_edges (x y z : List Vertex) (v : Vertex) :
    edgeList (x ++ v :: (y ++ v :: z)) =
      edgeList (x ++ [v]) ++ (edgeList (v :: (y ++ [v])) ++ edgeList (v :: z)) := by
  rw [edgeList_join x]
  exact congrArg (edgeList (x ++ [v]) ++ ·) (edgeList_join (v :: y) z v)

theorem cut_support (h : (edgeList (x ++ v :: (y ++ v :: z))).Nodup) :
    (edgeList (v :: (y ++ [v]))).Nodup ∧
    (edgeList (x ++ v :: z)).Nodup ∧
    Disjoint (support (v :: (y ++ [v]))) (support (x ++ v :: z)) ∧
    support (v :: (y ++ [v])) ∪ support (x ++ v :: z) =
      support (x ++ v :: (y ++ v :: z)) := by
  rw [cut_edges,List.nodup_append,List.nodup_append] at h
  obtain ⟨hx,⟨hy,hz,hyz⟩,hxy⟩ := h
  refine ⟨hy,?_,?_,?_⟩
  · rw [edgeList_join]
    exact hx.append hz (fun _ he₁ he₂ => hxy he₁ (List.mem_append_right _ he₂))
  · refine Finset.disjoint_left.mpr ?_
    intro e he hf
    simp only [support,edgeList_join x z v,List.mem_toFinset,List.mem_append] at he hf
    rcases hf with hf|hf
    · exact hxy hf (List.mem_append_left _ he)
    · exact hyz he hf
  · ext e
    simp only [support,cut_edges,edgeList_join x z v,mem_union,List.mem_toFinset,List.mem_append]
    tauto

/-- The interior portion is read from a nonempty prefix and its last step. -/
theorem Trail.prefix (h : Trail W (l ++ [b])) (hl : l ≠ []) :
    ∀ u ∈ l.tail, interior W u := by
  have hi := h.inner
  rw [List.tail_append_singleton_of_ne_nil hl,List.dropLast_append_cons] at hi
  simpa using hi

theorem Trail.simple (h : Trail W l) (hn : l.dropLast.Nodup) :
    Loop W (support l) l ∨ Arc W (support l) l := by
  have hne : l ≠ [] := fun he => by have := h.two; simp [he] at this
  have he : l = l.dropLast ++ [finish l] := by
    simpa [finish,List.getLast?_eq_getLast hne] using (List.dropLast_concat_getLast hne).symm
  obtain ⟨a,t,b,rfl⟩ : ∃ a t b, l = (a :: t) ++ [b] := by
    cases hd : l.dropLast with
    | nil =>
      rw [hd] at he
      have hc := h.two
      have := congrArg List.length he
      simp only [List.nil_append,List.length_cons,List.length_nil] at this
      omega
    | cons a t => exact ⟨a,t,finish l,by rwa [hd] at he⟩
  simp only [List.dropLast_append_cons,List.dropLast_single,List.append_nil] at hn
  have hi : ∀ u ∈ t, interior W u := h.prefix (by simp)
  have he := h.ends
  have hend : finish ((a :: t) ++ [b]) = b := List.getLastD_concat
  have hstart : start ((a :: t) ++ [b]) = a := rfl
  rw [hend,hstart] at he
  have hn' : (b :: t).Nodup := by
    rcases he with he|he
    · exact List.nodup_cons.mpr ⟨fun hm => he.2 (hi _ hm),(List.nodup_cons.mp hn).2⟩
    · rw [← he.2]; exact hn
  have tr : Trace (support ((a :: t) ++ [b])) ((a :: t) ++ [b]) := by
    refine ⟨h.two,chain_of_internal h.shared,?_,by simpa only [List.dropLast_append_cons,List.dropLast_single,List.append_nil] using hn,
      h.distinct,rfl⟩
    exact List.nodup_append_comm.mpr (show ([b] ++ t).Nodup from hn')
  rcases he with he | ⟨ha,rfl⟩
  · exact Or.inr ⟨tr,he.1,by rw [hend]; exact he.2,h.inner,h.shared⟩
  · refine Or.inl ⟨tr,hend,?_,h.shared⟩
    intro u hu
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with (rfl|hu)|rfl
    · exact ha
    · exact hi u hu
    · exact ha

/-- Cutting at a repeated vertex preserves the endpoints and leaves a
shorter trail. The first piece is entirely interior, including its root. -/
theorem Trail.cut (h : Trail W ((x ++ v :: (y ++ v :: z)) ++ [b]))
    (hn : (v :: y).Nodup) :
    Loop W (support (v :: (y ++ [v]))) (v :: (y ++ [v])) ∧
    Trail W ((x ++ v :: z) ++ [b]) ∧
    Disjoint (support (v :: (y ++ [v]))) (support ((x ++ v :: z) ++ [b])) ∧
    support (v :: (y ++ [v])) ∪ support ((x ++ v :: z) ++ [b]) =
      support ((x ++ v :: (y ++ v :: z)) ++ [b]) := by
  have hi := h.prefix (by simp)
  have hy : ∀ u ∈ v :: y, interior W u := by
    intro u hu
    apply hi
    cases x <;> simp only [List.nil_append,List.cons_append,List.tail_cons,
      List.mem_append,List.mem_cons] at hu ⊢ <;> tauto
  have hx : ∀ u ∈ (x ++ v :: z).tail, interior W u := by
    intro u hu
    apply hi
    cases x <;> simp only [List.nil_append,List.cons_append,List.tail_cons,
      List.mem_append,List.mem_cons] at hu ⊢ <;> tauto
  have hs := h.distinct
  simp only [List.append_assoc,List.cons_append] at hs
  obtain ⟨hn₁,hn₂,hd,he⟩ := cut_support hs
  have hc := h.shared
  simp only [List.append_assoc,List.cons_append] at hc
  rw [← he,union_subset_iff] at hc
  have he' : start ((x ++ v :: z) ++ [b]) = start ((x ++ v :: (y ++ v :: z)) ++ [b]) :=
    by cases x <;> rfl
  have hf : finish ((x ++ v :: z) ++ [b]) =
      finish ((x ++ v :: (y ++ v :: z)) ++ [b]) := by
    rw [finish,finish,List.getLastD_concat,List.getLastD_concat]
  refine ⟨⟨⟨by simp,chain_of_internal hc.1,?_,?_,hn₁,rfl⟩,?_,?_,hc.1⟩,
    ⟨by simp; omega,?_,?_,?_,by rw [he',hf]; exact h.ends⟩,?_,?_⟩
  · exact List.nodup_append_comm.mpr (show ([v] ++ y).Nodup from hn)
  · change ((v :: y) ++ [v]).dropLast.Nodup
    simpa only [List.dropLast_append_cons,List.dropLast_single,List.append_nil] using hn
  · exact List.getLastD_concat (l := v :: y)
  · intro u hu
    apply hy
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hu ⊢
    tauto
  · simpa only [List.append_assoc,List.cons_append] using hn₂
  · simpa only [List.append_assoc,List.cons_append] using hc.2
  · rw [List.tail_append_singleton_of_ne_nil (by simp),List.dropLast_append_cons]
    simpa using hx
  · simpa only [List.append_assoc,List.cons_append] using hd
  · simpa only [List.append_assoc,List.cons_append] using he

end
end Paper.RouteContour
