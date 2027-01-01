import Paper.ContourSplitMinimal

/-!
# A discrete winding function

A horizontal step contributes on the column it crosses, between its height
and the height of the first vertex. Vertical steps contribute zero. This
choice automatically closes an arc whose endpoints share an axis, without
introducing an auxiliary list of edges. Differences in the winding function
telescope to oriented edge traversals plus the possible closing segment.
-/

set_option autoImplicit false

namespace Paper.ContourSplit.Winding

noncomputable section

variable {a b : Vertex} {i j : ℤ} {l : List Vertex}

def mark (x i : ℤ) : ℤ := if x ≤ i then 1 else 0

def hit (x i : ℤ) : ℤ := if x = i then 1 else 0

def band (base i j : ℤ) (a b : Vertex) : ℤ :=
  (mark a.1 i - mark b.1 i) * (mark a.2 j - mark base j)

def lineSum (l : List Vertex) (f : Vertex → Vertex → ℤ) :=
  ((pairs l).map fun p => f p.1 p.2).sum

def wind (l : List Vertex) (i j : ℤ) := lineSum l (band (start l).2 i j)

def crossing (e : Edge) (f : Vertex → ℤ) (a b : Vertex) : ℤ :=
  if s(a,b) = e then f b - f a else 0

theorem mark_step (x i : ℤ) : mark x i - mark (x + 1) i = hit x i := by
  unfold mark hit
  split_ifs <;> omega

theorem mark_jump (x i : ℤ) : mark x i - mark x (i-1) = hit x i := by
  unfold mark hit
  split_ifs <;> omega

theorem mark_agree {x y i : ℤ} (h : ¬(min x y ≤ i ∧ i < max x y)) :
    mark x i = mark y i := by
  unfold mark
  split_ifs <;> omega

theorem step_cases (h : step a b) : ∃ x y : ℤ,
    (a = (x,y) ∧ b = (x+1,y)) ∨ (a = (x+1,y) ∧ b = (x,y)) ∨
    (a = (x,y) ∧ b = (x,y+1)) ∨ (a = (x,y+1) ∧ b = (x,y)) := by
  unfold step at h
  have hc : (b.1 = a.1 + 1 ∧ a.2 = b.2) ∨ (a.1 = b.1 + 1 ∧ a.2 = b.2) ∨
      (b.2 = a.2 + 1 ∧ a.1 = b.1) ∨ (a.2 = b.2 + 1 ∧ a.1 = b.1) := by omega
  rcases hc with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hy,hx⟩|⟨hy,hx⟩
  · exact ⟨_,_,.inl ⟨rfl,Prod.ext hx hy.symm⟩⟩
  · exact ⟨_,_,.inr (.inl ⟨Prod.ext hx hy,rfl⟩)⟩
  · exact ⟨_,_,.inr (.inr (.inl ⟨rfl,Prod.ext hx.symm hy⟩))⟩
  · exact ⟨_,_,.inr (.inr (.inr ⟨Prod.ext hx hy,rfl⟩))⟩

private theorem mark_reverse (x i : ℤ) : mark (x+1) i - mark x i = -hit x i := by
  rw [← mark_step,neg_sub]

theorem step_horizontal (h : step a b) (i j : ℤ) :
    crossing (horizontal i j) Prod.fst a b =
      (mark a.1 i - mark b.1 i) * hit a.2 j := by
  obtain ⟨x,y,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step_cases h
  · change (if horizontal x y = _ then _ else _) = _
    rw [mark_step]
    by_cases hx : x = i <;> by_cases hy : y = j <;> simp [hit,hx,hy]
  · unfold crossing
    rw [Sym2.eq_swap]
    change (if horizontal x y = _ then _ else _) = _
    rw [mark_reverse]
    by_cases hx : x = i <;> by_cases hy : y = j <;> simp [hit,hx,hy]
  · change (if vertical x y = _ then _ else _) = _
    simp
  · unfold crossing
    rw [Sym2.eq_swap]
    change (if vertical x y = _ then _ else _) = _
    simp

theorem step_vertical (h : step a b) (i j : ℤ) :
    crossing (vertical i j) Prod.snd a b =
      hit b.1 i * (mark a.2 j - mark b.2 j) := by
  obtain ⟨x,y,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step_cases h
  · change (if horizontal x y = _ then _ else _) = _
    simp
  · unfold crossing
    rw [Sym2.eq_swap]
    change (if horizontal x y = _ then _ else _) = _
    simp
  · change (if vertical x y = _ then _ else _) = _
    rw [mark_step]
    by_cases hx : x = i <;> by_cases hy : y = j <;> simp [hit,hx,hy]
  · unfold crossing
    rw [Sym2.eq_swap]
    change (if vertical x y = _ then _ else _) = _
    rw [mark_reverse]
    by_cases hx : x = i <;> by_cases hy : y = j <;> simp [hit,hx,hy]

theorem lineSum_step (f : Vertex → Vertex → ℤ) (a b : Vertex) (l : List Vertex) :
    lineSum (a :: b :: l) f = f a b + lineSum (b :: l) f := by
  simp [lineSum,pairs]

theorem transport (hc : List.Chain' step l)
    (f g u : Vertex → Vertex → ℤ) (φ : Vertex → ℤ)
    (hs : ∀ a b, step a b → f a b - g a b = u a b + (φ b - φ a)) :
    lineSum l f - lineSum l g = lineSum l u + (φ (finish l) - φ (start l)) := by
  induction l with
  | nil => simp [lineSum,pairs,finish,start]
  | cons a t ih =>
    cases t with
    | nil => simp [lineSum,pairs,finish,start]
    | cons b t =>
      obtain ⟨hab,hc⟩ := List.chain'_cons.mp hc
      have h₁ := ih hc
      have h₂ := hs a b hab
      have he : finish (a :: b :: t) = finish (b :: t) := rfl
      rw [lineSum_step,lineSum_step,lineSum_step,he]
      simp only [start,List.headD_cons] at h₁ ⊢
      omega

theorem horizontal_difference (hc : List.Chain' step l) (i j : ℤ) :
    wind l i j - wind l i (j-1) =
      lineSum l (crossing (horizontal i j) Prod.fst) +
        ((mark (finish l).1 i - mark (start l).1 i) * hit (start l).2 j) := by
  rw [sub_mul]
  apply transport hc _ _ _ (fun v => mark v.1 i * hit (start l).2 j)
  intro a b h
  rw [step_horizontal h]
  unfold band
  rw [← mark_jump,← mark_jump]
  ring

theorem vertical_difference (hc : List.Chain' step l) (i j : ℤ) :
    wind l (i-1) j - wind l i j =
      lineSum l (crossing (vertical i j) Prod.snd) +
        (hit (finish l).1 i * (mark (finish l).2 j - mark (start l).2 j)) := by
  have h := transport hc (band (start l).2 (i-1) j) (band (start l).2 i j)
    (crossing (vertical i j) Prod.snd)
    (fun v => hit v.1 i * (mark v.2 j - mark (start l).2 j))
  simp only [sub_self,mul_zero,sub_zero] at h
  apply h
  intro a b he
  rw [step_vertical he]
  unfold band
  rw [← mark_jump,← mark_jump]
  ring

/-- The winding difference across an edge detects membership exactly,
with absolute value one whenever the edge is present. -/
def Across (C : Finset Edge) (e : Edge) (z : ℤ) : Prop :=
  (e ∉ C ∧ z = 0) ∨ (e ∈ C ∧ (z = 1 ∨ z = -1))

theorem crossing_size {e : Edge} {f : Vertex → ℤ}
    (hu : ∀ a b, s(a,b) = e → f b - f a = 1 ∨ f b - f a = -1)
    (hn : (edgeList l).Nodup) :
    Across (edgeList l).toFinset e (lineSum l (crossing e f)) := by
  induction l with
  | nil => simp [Across,lineSum,edgeList,pairs]
  | cons a t ih =>
    cases t with
    | nil => simp [Across,lineSum,edgeList,pairs]
    | cons b t =>
      rw [edgeList_step,List.nodup_cons] at hn
      rw [edgeList_step,List.toFinset_cons,lineSum_step]
      have ht := ih hn.2
      by_cases he : s(a,b) = e
      · subst e
        have hzero : lineSum (b :: t) (crossing s(a,b) f) = 0 :=
          (ht.resolve_right (fun h => hn.1 (List.mem_toFinset.mp h.1))).2
        right
        refine ⟨Finset.mem_insert_self _ _,?_⟩
        rw [hzero,add_zero,crossing,if_pos rfl]
        exact hu a b rfl
      · simpa only [Across,crossing,if_neg he,zero_add,Finset.mem_insert,Ne.symm he,
          false_or] using ht

theorem horizontal_size {C : Finset Edge} (ht : Trace C l) (i j : ℤ) :
    Across C (horizontal i j) (lineSum l (crossing (horizontal i j) Prod.fst)) := by
  rw [← ht.support]
  apply crossing_size _ ht.distinct
  intro a b h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem vertical_size {C : Finset Edge} (ht : Trace C l) (i j : ℤ) :
    Across C (vertical i j) (lineSum l (crossing (vertical i j) Prod.snd)) := by
  rw [← ht.support]
  apply crossing_size _ ht.distinct
  intro a b h
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

variable {W : Finset FinalLayer.Point} {C : Finset Edge}

theorem across_horizontal (ht : Trace C l) (hs : straight W (start l) (finish l))
    (h : horizontal i j ∈ internal W ∨ (start l).1 = (finish l).1) :
    Across C (horizontal i j) (wind l i j - wind l i (j-1)) := by
  rw [horizontal_difference ht.chain]
  have he : (mark (finish l).1 i - mark (start l).1 i) * hit (start l).2 j = 0 := by
    rcases h with h|h
    · rcases hs with ⟨_,hs⟩|⟨he,_⟩
      · by_cases hj : (start l).2 = j
        · subst j
          have hm : mark (start l).1 i = mark (finish l).1 i :=
            mark_agree (fun ⟨h₁,h₂⟩ => hs i h₁ h₂ h)
          rw [hm,sub_self,zero_mul]
        · simp [hit,hj]
      · rw [he,sub_self,zero_mul]
    · rw [h,sub_self,zero_mul]
  rw [he,add_zero]
  exact horizontal_size ht i j

theorem across_vertical (ht : Trace C l) (hs : straight W (start l) (finish l))
    (h : vertical i j ∈ internal W ∨ (start l).2 = (finish l).2) :
    Across C (vertical i j) (wind l (i-1) j - wind l i j) := by
  rw [vertical_difference ht.chain]
  have he : hit (finish l).1 i * (mark (finish l).2 j - mark (start l).2 j) = 0 := by
    rcases h with h|h
    · rcases hs with ⟨he,_⟩|⟨he,hs⟩
      · rw [he,sub_self,mul_zero]
      · by_cases hi : (finish l).1 = i
        · subst i
          rw [← he] at h
          have hm : mark (start l).2 j = mark (finish l).2 j :=
            mark_agree (fun ⟨h₁,h₂⟩ => hs j h₁ h₂ h)
          rw [hm,sub_self,mul_zero]
        · simp [hit,hi]
    · rw [h,sub_self,mul_zero]
  rw [he,add_zero]
  exact vertical_size ht i j

end

end Paper.ContourSplit.Winding
