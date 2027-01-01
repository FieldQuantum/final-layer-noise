import Paper.ContourWalkBounds

/-!
# Covering the surviving catalogue by the five estimates

Each witness is a route through exactly the given physical edge set.
A contour with multiple witnesses is counted at most once per class.
The pressure estimate permits overlaps between classes.
-/
set_option autoImplicit false

namespace Paper.ContourWalk
open ContourSplit Finset

variable {W : Finset FinalLayer.Point} {m : Fin 4} {S : Family}
    {c A P J : ℕ} {θ : ℝ}

def ShortLoop (m : Fin 4) (V : Finset Vertex) (c : ℕ) (C : Finset Edge) :=
  C.card ≤ 104 ∧ ∃ l, Tour m V C l ∧ above c C.card (integral false l)

def LongLoop (m : Fin 4) (V : Finset Vertex) (C : Finset Edge) :=
  104 < C.card ∧ ∃ l, Tour m V C l

def OrdinaryArc (m : Fin 4) (f : Axis) (F : Finset Vertex) (c : ℕ) (C : Finset Edge) :=
  C.card ≤ 56 ∧ Flat m f F c C

def LongArc (m : Fin 4) (E : Finset Dart) (C : Finset Edge) :=
  56 < C.card ∧ Both m E C

def ExceptionalArc (m : Fin 4) (B : ℕ → Finset Dart) (C : Finset Edge) :=
  C.card ≤ 56 ∧ Both m (B C.card) C

def Covered (chart : ContourShape.Chart W A P J) (m : Fin 4) (c : ℕ) (C : Finset Edge) :=
  ShortLoop m chart.roots c C ∨ LongLoop m chart.roots C ∨
    OrdinaryArc m chart.axis chart.F c C ∨ LongArc m chart.pairs C ∨
    ExceptionalArc m chart.bad C

theorem cover (chart : ContourShape.Chart W A P J) {C : Finset Edge}
    (h : C ∈ catalogue W m θ)
    (hl : ∀ v, Loop W C v → C.card ≤ 104 → survives c C.card (area v))
    (ha : ∀ v, Arc W C v → C.card ≤ 56 →
      straight W (start v) (finish v) → survives c C.card (area v)) :
    Covered chart m c C := by
  obtain ⟨v,hv | hv⟩ := (mem_catalogue.mp h).1
  · rcases le_or_gt C.card 104 with hk | hk
    · exact Or.inl ⟨hk,orient_loop chart h hv (hl v hv hk)⟩
    · exact Or.inr (Or.inl ⟨hk,_,tour_of_loop chart h hv⟩)
  · right; right
    rcases le_or_gt C.card 56 with hk | hk
    · rcases classify_arc chart h hv hk (ha v hv hk) with he | ho
      · exact Or.inr (Or.inr ⟨hk,he⟩)
      · exact Or.inl ⟨hk,ho⟩
    · exact Or.inr (Or.inl ⟨hk,both_arc chart h hv⟩)

theorem counts_of_cover (chart : ContourShape.Chart W A P J) (hc : 867 ≤ c)
    (h : ∀ C ∈ S, Covered chart m c C) :
    ContourPressure.Counts card S c A P J := by
  classical
  refine ⟨S.filter (ShortLoop m chart.roots c),S.filter (LongLoop m chart.roots),
    S.filter (OrdinaryArc m chart.axis chart.F c),S.filter (LongArc m chart.pairs),
    S.filter (ExceptionalArc m chart.bad),?_,?_,?_,?_,?_,?_,?_⟩
  · intro C hC
    simp only [mem_union,mem_filter,hC,true_and,or_assoc]
    exact h C hC
  · intro C hC
    obtain ⟨hk,l,ht,hs⟩ := (mem_filter.mp hC).2
    exact ⟨ht.min_length hc hs,hk,ht.even⟩
  · intro C hC
    obtain ⟨hk,l,ht⟩ := (mem_filter.mp hC).2
    refine ⟨?_,ht.even⟩
    obtain ⟨n,hn⟩ := ht.even
    omega
  · intro C hC
    obtain ⟨hk,p,q,e,d,l,ht,_,hy,_,hs⟩ := (mem_filter.mp hC).2
    exact ⟨ht.min_length hc hy hs,hk⟩
  · intro C hC
    exact (mem_filter.mp hC).2.1
  · intro C hC
    obtain ⟨_,p,q,e,d,l,ht,_⟩ := (mem_filter.mp hC).2
    exact ht.positive
  · intro k
    exact ⟨short_bound (m := m) chart.roots_card (fun _ hC => (mem_filter.mp hC).2.2) k,
      long_bound (m := m) chart.roots_card (fun _ hC => (mem_filter.mp hC).2.2) k,
      flat_bound (m := m) (f := chart.axis) chart.F_card (fun _ hC => (mem_filter.mp hC).2.2) k,
      arc_bound (m := m) chart.pairs_card (fun _ hC => (mem_filter.mp hC).2.2) k,
      exceptional_bound (m := m) chart.bad_card (fun _ hC => (mem_filter.mp hC).2.2) k⟩

theorem counts_of_survival (chart : ContourShape.Chart W A P J) (hc : 867 ≤ c)
    (hl : ∀ C ∈ catalogue W m θ, ∀ v, Loop W C v →
      C.card ≤ 104 → survives c C.card (area v))
    (ha : ∀ C ∈ catalogue W m θ, ∀ v, Arc W C v → C.card ≤ 56 →
      straight W (start v) (finish v) → survives c C.card (area v)) :
    ContourPressure.Counts card (catalogue W m θ) c A P J :=
  counts_of_cover chart hc (fun C hC => cover chart hC (hl C hC) (ha C hC))

end Paper.ContourWalk
