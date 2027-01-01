import Paper.ContourSplitPartition

/-!
# S11. Pair the physical wall edges before tracing them

The local rule depends only on the incident edge set. We establish the
tracing statements for every fixed pairing. A boundary vertex has no
partner operation in the traversal, even if its degree happens to be even.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset ContourSplit
open FinalLayer (Point)

noncomputable section

abbrev Rule := Vertex → Edge → Edge

def Perfect (E : Finset Edge) (p : Edge → Edge) : Prop :=
  ∀ e ∈ E, p e ∈ E ∧ p e ≠ e ∧ p (p e) = e

/-- Pair two unused edges and recurse on the rest. -/
theorem perfect_exists (E : Finset Edge) (h : E.card % 2 = 0) : ∃ p, Perfect E p := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | he
    · exact ⟨id, by simp [Perfect]⟩
    have hc := card_pos.mpr he
    obtain ⟨a,ha⟩ := he
    obtain ⟨b,hb,hba⟩ := exists_ne_of_one_lt_card (show 1 < E.card by omega) a
    have hb' := mem_erase.mpr ⟨hba,hb⟩
    obtain ⟨p,hp⟩ := ih ((E.erase a).erase b)
      (Finset.ssubset_of_ssubset_of_subset (erase_ssubset hb') (erase_subset _ _))
      (by rw [card_erase_of_mem hb', card_erase_of_mem ha]; omega)
    refine ⟨fun e => if e = a then b else if e = b then a else p e, ?_⟩
    intro e he
    by_cases h₁ : e = a
    · subst e
      simp [ha,hb,hba]
    by_cases h₂ : e = b
    · subst e
      simp [ha,hba,hba.symm]
    obtain ⟨hm,hn,hi⟩ := hp e (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,he⟩⟩)
    obtain ⟨h₃,h₄⟩ := mem_erase.mp hm
    obtain ⟨h₅,h₆⟩ := mem_erase.mp h₄
    simp [h₁,h₂,h₃,h₅,h₆,hn,hi]

def localPair (E : Finset Edge) : Edge → Edge :=
  if h : E.card % 2 = 0 then (perfect_exists E h).choose else id

open scoped Classical in
def fixed (W : Finset Point) (D : Finset Edge) : Rule :=
  fun v => if interior W v then localPair (incident D v) else id

variable {W : Finset Point} {C D : Finset Edge} {p : Rule}
  {v a b c : Vertex} {e f g u : Edge}

structure Paired (W : Finset Point) (p : Rule) (D : Finset Edge) : Prop where
  shared : D ⊆ internal W
  perfect : ∀ v, interior W v → Perfect (incident D v) (p v)

theorem fixed_paired (hs : D ⊆ internal W) (hb : Balanced W D) :
    Paired W (fixed W D) D where
  shared := hs
  perfect v hv := by
    rw [fixed,if_pos hv,localPair,dif_pos (hb v hv)]
    exact (perfect_exists _ (hb v hv)).choose_spec

theorem fixed_walls (W S : Finset Point) : Paired W (fixed W (walls W S)) (walls W S) :=
  fixed_paired (walls_subset W S) (walls_balanced W S)

theorem fixed_boundary (D : Finset Edge) (h : ¬interior W v) : fixed W D v = id := by
  rw [fixed,if_neg h]

/-- The remaining edges use exactly the original rule. -/
theorem Paired.sdiff (h : Paired W p D) (hc : Paired W p C) : Paired W p (D \ C) := by
  refine ⟨sdiff_subset.trans h.shared,?_⟩
  intro v hv e he
  obtain ⟨⟨hd,hn⟩,hve⟩ := (mem_filter.mp he).imp_left mem_sdiff.mp
  obtain ⟨hm,hne,hp⟩ := h.perfect v hv e (mem_filter.mpr ⟨hd,hve⟩)
  obtain ⟨hd',hv'⟩ := mem_filter.mp hm
  refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hd',?_⟩,hv'⟩,hne,hp⟩
  intro hf
  have ht := (hc.perfect v hv _ (mem_filter.mpr ⟨hf,hv'⟩)).1
  rw [hp] at ht
  exact hn (mem_filter.mp ht).1

/-- At intermediate times only the two open ends lack a mate.
We distinguish a vertex-edge incidence from the edge itself. -/
def Matched (C : Finset Edge) (a b : Vertex) (e g : Edge) (v : Vertex) (u : Edge) : Prop :=
  u ∈ incident C v ∧ ¬(v = a ∧ u = e) ∧ ¬(v = b ∧ u = g)

def Partial (W : Finset Point) (p : Rule) (C : Finset Edge)
    (a b : Vertex) (e g : Edge) : Prop :=
  ∀ v, interior W v → ∀ u, Matched C a b e g v u → Matched C a b e g v (p v u)

theorem singleton_partial (W : Finset Point) (p : Rule) (a b : Vertex) :
    Partial W p {s(a,b)} a b s(a,b) s(a,b) := by
  intro v _ u hu
  obtain ⟨hu,h₁,h₂⟩ := hu
  obtain ⟨he,hv⟩ := mem_filter.mp hu
  obtain rfl := mem_singleton.mp he
  rcases Sym2.mem_iff.mp hv with rfl|rfl
  · exact (h₁ ⟨rfl,rfl⟩).elim
  · exact (h₂ ⟨rfl,rfl⟩).elim

/-- The new edge closes one pair at the previous head and leaves its
other end open. All previously matched incidences stay matched. -/
theorem matched_step (he : e ∈ incident C a) (hopen : ¬(a = b ∧ e = g))
    (hg : g ∈ C) (hf : s(c,a) ∉ C) (hca : c ≠ a) :
    Matched (insert s(c,a) C) c b s(c,a) g v u ↔
      Matched C a b e g v u ∨ (v = a ∧ (u = e ∨ u = s(c,a))) := by
  have hne : e ≠ s(c,a) := fun h => hf (h ▸ (mem_filter.mp he).1)
  have hng : s(c,a) ≠ g := fun h => hf (h ▸ hg)
  constructor
  · rintro ⟨h,h₁,h₂⟩
    obtain ⟨hu,hv⟩ := mem_filter.mp h
    rcases mem_insert.mp hu with rfl|hu
    · right
      exact ⟨(Sym2.mem_iff.mp hv).resolve_left (fun h => h₁ ⟨h,rfl⟩), Or.inr rfl⟩
    by_cases h : v = a ∧ u = e
    · exact Or.inr ⟨h.1,Or.inl h.2⟩
    · exact Or.inl ⟨mem_filter.mpr ⟨hu,hv⟩,h,h₂⟩
  · rintro (⟨h,_,h₂⟩|⟨rfl,rfl|rfl⟩)
    · exact ⟨incident_mono (subset_insert _ _) h,fun h' => hf (h'.2 ▸ (mem_filter.mp h).1),h₂⟩
    · exact ⟨incident_mono (subset_insert _ _) he,fun h => hne h.2,hopen⟩
    · exact ⟨mem_filter.mpr ⟨mem_insert_self _ _,Sym2.mem_mk_right _ _⟩,
        fun h => hca h.1.symm,fun h => hng h.2⟩

theorem Partial.step (h : Partial W p C a b e g)
    (he : e ∈ incident C a) (hopen : ¬(a = b ∧ e = g))
    (hg : g ∈ C) (hf : s(c,a) ∉ C) (hca : c ≠ a)
    (h₁ : p a e = s(c,a)) (h₂ : p a s(c,a) = e) :
    Partial W p (insert s(c,a) C) c b s(c,a) g := by
  intro v hv u hu
  rw [matched_step he hopen hg hf hca] at hu ⊢
  rcases hu with hu|⟨rfl,rfl|rfl⟩
  · exact Or.inl (h v hv u hu)
  · exact Or.inr ⟨rfl,Or.inr h₁⟩
  · exact Or.inr ⟨rfl,Or.inl h₂⟩

/-- A continuation that is already used must be the opposite open end.
Visiting an interior vertex twice is itself no reason to stop. -/
theorem Partial.meet (h : Partial W p C a b e g) (hp : Paired W p D)
    (hs : C ⊆ D) (ha : interior W a) (he : e ∈ incident C a)
    (hm : p a e ∈ C) : a = b ∧ p a e = g := by
  obtain ⟨hv,hne,hback⟩ := hp.perfect a ha _ (incident_mono hs he)
  by_contra h₁
  have matched : Matched C a b e g a (p a e) :=
    ⟨mem_filter.mpr ⟨hm,(mem_filter.mp hv).2⟩,fun h₂ => hne h₂.2,h₁⟩
  exact (h _ ha _ matched).2.1 ⟨rfl,hback⟩

def Complete (W : Finset Point) (p : Rule) (a b : Vertex) (e g : Edge) : Prop :=
  (¬interior W a ∧ ¬interior W b) ∨ (interior W a ∧ a = b ∧ p a e = g)

theorem Partial.complete (h : Partial W p C a b e g) (hp : Paired W p D)
    (hs : C ⊆ D) (he : e ∈ incident C a) (hg : g ∈ C)
    (hd : Complete W p a b e g) : Paired W p C := by
  refine ⟨hs.trans hp.shared,?_⟩
  intro v hv u hu
  obtain ⟨hf,hne,hback⟩ := hp.perfect v hv _ (incident_mono hs hu)
  refine ⟨?_,hne,hback⟩
  by_cases h₁ : v = a ∧ u = e
  · obtain ⟨rfl,rfl⟩ := h₁
    obtain ⟨_,_,hm⟩ := hd.resolve_left (fun h => h.1 hv)
    exact mem_filter.mpr ⟨hm.symm ▸ hg,(mem_filter.mp hf).2⟩
  by_cases h₂ : v = b ∧ u = g
  · obtain ⟨rfl,rfl⟩ := h₂
    obtain ⟨_,rfl,hm⟩ := hd.resolve_left (fun h => h.2 hv)
    rw [← hm,(hp.perfect _ hv _ (incident_mono hs he)).2.2]
    exact he
  exact (h v hv u ⟨hu,h₁,h₂⟩).1

end
end Paper.RouteContour
