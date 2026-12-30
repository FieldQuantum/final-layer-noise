import Paper.ContourSplitExtract

/-!
# Minimality of a simple contour

An interior-even subset of a simple contour is either empty or the entire
contour. At every intermediate vertex the full degree is at most two.
This observation will replace a topological separation argument when we
show that a signed winding function cannot have both signs.
-/

set_option autoImplicit false

namespace Paper.ContourSplit

open Finset
open FinalLayer (Point)

noncomputable section

variable {W : Finset Point} {C D : Finset Edge} {l : List Vertex}

theorem incident_all (hsub : D ⊆ C) (hb : Balanced W D) {v : Vertex}
    (hv : interior W v) (hle : (incident C v).card ≤ 2)
    (hne : (incident D v).Nonempty) : incident D v = incident C v := by
  have hpos := card_pos.mpr hne
  have he := hb v hv
  exact eq_of_subset_of_card_le (incident_mono hsub) (by omega)

private theorem pair_membership (hsub : D ⊆ C) (hb : Balanced W D)
    {a b c : Vertex} (hv : interior W b) (hle : (incident C b).card ≤ 2)
    (ha : s(a,b) ∈ C) (hc : s(b,c) ∈ C) : s(a,b) ∈ D ↔ s(b,c) ∈ D := by
  constructor
  · intro h
    have hne : (incident D b).Nonempty := ⟨_,mem_filter.mpr ⟨h,Sym2.mem_mk_right _ _⟩⟩
    have hm : s(b,c) ∈ incident D b := by
      rw [incident_all hsub hb hv hle hne]
      exact mem_filter.mpr ⟨hc,Sym2.mem_mk_left _ _⟩
    exact (mem_filter.mp hm).1
  · intro h
    have hne : (incident D b).Nonempty := ⟨_,mem_filter.mpr ⟨h,Sym2.mem_mk_left _ _⟩⟩
    have hm : s(a,b) ∈ incident D b := by
      rw [incident_all hsub hb hv hle hne]
      exact mem_filter.mpr ⟨ha,Sym2.mem_mk_right _ _⟩
    exact (mem_filter.mp hm).1

private theorem membership_alternative (hsub : D ⊆ C) (hb : Balanced W D)
    (hle : ∀ v, (incident C v).card ≤ 2)
    (hi : ∀ v ∈ l.tail.dropLast, interior W v) (hs : ∀ e ∈ edgeList l, e ∈ C) :
    (∀ e ∈ edgeList l, e ∈ D) ∨ (∀ e ∈ edgeList l, e ∉ D) := by
  induction l with
  | nil => simp [edgeList,pairs]
  | cons a t ih =>
    cases t with
    | nil => simp [edgeList,pairs]
    | cons b t =>
      cases t with
      | nil => simp [edgeList,pairs,or_not]
      | cons c t =>
        rw [edgeList_step,List.forall_mem_cons] at hs
        simp only [List.tail_cons,List.dropLast_cons₂,List.forall_mem_cons] at hi
        have he := pair_membership hsub hb hi.1 (hle b) hs.1
          (show s(b,c) ∈ C from hs.2 _ (by simp [edgeList_step]))
        rw [edgeList_step,List.forall_mem_cons,List.forall_mem_cons]
        rcases ih hi.2 hs.2 with hall | hnone
        · exact .inl ⟨he.mpr (hall _ (by simp [edgeList_step])),hall⟩
        · exact .inr ⟨mt he.mp (hnone _ (by simp [edgeList_step])),hnone⟩

theorem Contour.minimal (hc : Contour W C) (hsub : D ⊆ C) (hb : Balanced W D)
    (hne : D.Nonempty) : D = C := by
  obtain ⟨l,hl⟩ := hc
  have ht : Trace C l := hl.elim Loop.toTrace Arc.toTrace
  have hi : ∀ v ∈ l.tail.dropLast, interior W v := by
    rcases hl with hl|hl
    · exact fun _ hv => hl.inside _ (List.tail_subset _
        ((List.dropLast_sublist _).subset hv))
    · exact hl.inside
  have hm (e : Edge) : e ∈ edgeList l ↔ e ∈ C := by rw [← ht.support,List.mem_toFinset]
  rcases membership_alternative hsub hb ht.incident_le hi (fun e h => (hm e).mp h) with h|h
  · exact Subset.antisymm hsub (fun e he => h e ((hm e).mpr he))
  · obtain ⟨e,he⟩ := hne
    exact (h e ((hm e).mpr (hsub he)) he).elim

end

end Paper.ContourSplit
