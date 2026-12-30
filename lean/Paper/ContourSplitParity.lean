import Paper.ContourSplitGrid

/-!
# Even interior degrees

At an interior corner there are four incident grid edges. Reading the four
adjacent cells in cyclic order gives an even number of label changes. A trace
from boundary to boundary or a closed trace has even interior degrees too,
so removing it preserves this condition.
-/

set_option autoImplicit false

namespace Paper.ContourSplit

open Finset
open FinalLayer (Point)

noncomputable section

variable {W : Finset Point} {C D : Finset Edge} {v : Vertex}

def incident (C : Finset Edge) (v : Vertex) := C.filter fun d => v ∈ d

def Balanced (W : Finset Point) (C : Finset Edge) : Prop :=
  ∀ v, interior W v → (incident C v).card % 2 = 0

theorem incident_mono (h : C ⊆ D) : incident C v ⊆ incident D v :=
  filter_subset_filter _ h

theorem Balanced.sdiff (hd : Balanced W D) (hc : Balanced W C) (h : C ⊆ D) :
    Balanced W (D \ C) := by
  intro v hv
  have he : incident (D \ C) v = incident D v \ incident C v := by
    ext e
    simp only [incident, mem_filter, mem_sdiff]
    tauto
  rw [he, card_sdiff (incident_mono h)]
  have h₁ := hd v hv
  have h₂ := hc v hv
  omega

theorem Balanced.extend {u : Vertex} (hd : Balanced W D) (hv : interior W v)
    (he : s(v,u) ∈ D) : ∃ w, s(w,v) ∈ D ∧ w ≠ u := by
  have hm : s(v,u) ∈ incident D v := mem_filter.mpr ⟨he,Sym2.mem_mk_left _ _⟩
  have h₁ := card_pos.mpr (show (incident D v).Nonempty from ⟨_,hm⟩)
  have h₂ := hd v hv
  obtain ⟨e,he',hne⟩ := exists_ne_of_one_lt_card
    (show 1 < (incident D v).card by omega) s(v,u)
  obtain ⟨hm',hv'⟩ := mem_filter.mp he'
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hv'
  exact ⟨w,Sym2.eq_swap ▸ hm',fun h => hne (by rw [h])⟩

def faces (x y : ℤ) : Finset Edge :=
  {horizontal x y, vertical x y, horizontal (x-1) y, vertical x (y-1)}

theorem incident_eq (h : C ⊆ internal W) (x y : ℤ) :
    incident C (x,y) = (faces x y).filter (· ∈ C) := by
  ext d
  simp only [incident, mem_filter, faces, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hc,hv⟩
    refine ⟨?_, hc⟩
    obtain ⟨u,v,rfl|rfl⟩ := internal_cases (h hc)
    · simp only [horizontal, Sym2.mem_iff, Prod.mk.injEq] at hv
      simp only [horizontal_inj, horizontal_ne_vertical]
      omega
    · simp only [vertical, Sym2.mem_iff, Prod.mk.injEq] at hv
      simp only [vertical_inj, vertical_ne_horizontal]
      omega
  · rintro ⟨rfl|rfl|rfl|rfl,hc⟩ <;> exact ⟨hc,by simp [horizontal,vertical]⟩

private theorem parity_four (a b c d : Prop) [Decidable a] [Decidable b]
    [Decidable c] [Decidable d] :
    ((if ¬(a ↔ d) then 1 else 0) + ((if ¬(a ↔ b) then 1 else 0) +
      ((if ¬(b ↔ c) then 1 else 0) + (if ¬(d ↔ c) then 1 else 0)))) % 2 = 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp [ha,hb,hc,hd]

theorem walls_balanced (W S : Finset Point) : Balanced W (walls W S) := by
  classical
  rintro ⟨x,y⟩ ⟨ha,hb,hc,hd⟩
  have h₁ : horizontal x y ∈ internal W := mem_horizontal.mpr ⟨ha,hd⟩
  have h₂ : vertical x y ∈ internal W := mem_vertical.mpr ⟨ha,hb⟩
  have h₃ : horizontal (x-1) y ∈ internal W := mem_horizontal.mpr ⟨hb,hc⟩
  have h₄ : vertical x (y-1) ∈ internal W := mem_vertical.mpr ⟨hd,hc⟩
  rw [incident_eq (walls_subset W S), card_filter]
  unfold faces
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_insert (by simp), sum_singleton]
  simp only [mem_horizontal_walls h₁,mem_vertical_walls h₂,mem_horizontal_walls h₃,
    mem_vertical_walls h₄]
  exact parity_four _ _ _ _

variable {l : List Vertex}

theorem edgeList_step (a b : Vertex) (t : List Vertex) :
    edgeList (a :: b :: t) = s(a,b) :: edgeList (b :: t) := by
  simp [edgeList, pairs]

local instance : BEq Vertex := instBEqOfDecidableEq

private theorem count_step (a b v : Vertex) (hab : a ≠ b) :
    (if v ∈ s(a,b) then 1 else 0) =
      (if a == v then 1 else 0) + (if b == v then 1 else 0) := by
  by_cases ha : v = a
  · subst v
    simp [hab.symm]
  by_cases hb : v = b
  · subst v
    simp [hab]
  simp [Sym2.mem_iff, ha, hb, Ne.symm ha, Ne.symm hb]

theorem incident_insert (d : Edge) (v : Vertex) (C : Finset Edge) (hd : d ∉ C) :
    (incident (insert d C) v).card = (incident C v).card + (if v ∈ d then 1 else 0) := by
  by_cases hv : v ∈ d <;> simp [incident, filter_insert, hv, hd]

theorem incident_list (v : Vertex) (l : List Vertex) (hc : List.Chain' step l)
    (hn : (edgeList l).Nodup) :
    (incident (edgeList l).toFinset v).card =
      l.tail.count v + l.dropLast.count v := by
  induction l with
  | nil => simp [incident, edgeList, pairs]
  | cons a t ih =>
    cases t with
    | nil => simp [incident, edgeList, pairs]
    | cons b t =>
      rw [edgeList_step, List.nodup_cons] at hn
      obtain ⟨hab,hc⟩ := List.chain'_cons.mp hc
      rw [edgeList_step, List.toFinset_cons, incident_insert _ _ _
        (by simpa using hn.1), ih hc hn.2, count_step _ _ _ (step_ne hab)]
      simp only [List.tail_cons, List.dropLast_cons₂, List.count_cons]
      omega

theorem Trace.incident_count (h : Trace C l) (v : Vertex) :
    (incident C v).card = l.tail.count v + l.dropLast.count v := by
  rw [← h.support]
  exact incident_list v l h.chain h.distinct

theorem Trace.incident_le (h : Trace C l) (v : Vertex) : (incident C v).card ≤ 2 := by
  rw [h.incident_count]
  exact Nat.add_le_add (List.nodup_iff_count_le_one.mp h.tail v)
    (List.nodup_iff_count_le_one.mp h.drop v)

theorem Trace.balanced (h : Trace C l)
    (hv : ∀ v, interior W v → (start l = v ↔ finish l = v)) : Balanced W C := by
  intro v hi
  have hne : l ≠ [] := by
    have := h.two
    exact fun he => by simp [he] at this
  have ha : start l :: l.tail = l := by
    cases l <;> simp_all [start]
  have hb : l.dropLast ++ [finish l] = l := by
    simpa [finish, List.getLast?_eq_getLast hne] using List.dropLast_concat_getLast hne
  have he := congrArg (List.count v) (ha.trans hb.symm)
  simp only [List.count_cons, List.count_append, List.count_singleton, beq_iff_eq,
    hv v hi, List.count_nil, zero_add] at he
  rw [h.incident_count, Nat.add_right_cancel he, ← two_mul, Nat.mul_mod_right]

theorem Contour.balanced (h : Contour W C) : Balanced W C := by
  obtain ⟨l,hl|hl⟩ := h
  · exact hl.toTrace.balanced (fun v _ => by rw [hl.closed])
  · apply hl.toTrace.balanced
    intro v hv
    exact iff_of_false (fun he => hl.first (he.symm ▸ hv)) (fun he => hl.last (he.symm ▸ hv))

end

end Paper.ContourSplit
