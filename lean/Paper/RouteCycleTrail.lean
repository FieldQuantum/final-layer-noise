import Paper.RouteCycleDefs
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Nat.Find

/-!
# Following unused dual edges

At the two ends of a trail the difference between the arrival and
departure counts is the only possible source of odd degree. Consequently
a trail that cannot be extended must return to its starting point.
-/
set_option autoImplicit false
namespace Paper.RouteCycle
open Finset

variable {V E : Type*} {ends : E → V × V} {u v w x : V}
  {e : E} {l r : List E} {s t : List V} {A : Finset E}

theorem Step.left (h : Step ends e u v) : Inc ends e u :=
  h.elim (fun p => Or.inl p.1) (fun p => Or.inr p.2)

theorem Step.right (h : Step ends e u v) : Inc ends e v :=
  h.elim (fun p => Or.inr p.2) (fun p => Or.inl p.1)

theorem Inc.step (h : Inc ends e u) : ∃ v, Step ends e u v := by
  rcases h with h|h
  · exact ⟨_,Or.inl ⟨h,rfl⟩⟩
  · exact ⟨_,Or.inr ⟨rfl,h⟩⟩

theorem Walk.append (h : Walk ends u l s v) (g : Walk ends v r t w) :
    Walk ends u (l ++ r) (s ++ t) w := by
  induction h with
  | nil => exact g
  | cons ha _ ih => exact Walk.cons ha (ih g)

theorem Walk.snoc (h : Walk ends u l s v) (he : Step ends e v w) :
    Walk ends u (l ++ [e]) (s ++ [v]) w :=
  h.append (Walk.cons he (Walk.nil _))

variable [DecidableEq V] [DecidableEq E]

/-- Departure counts give the degree in the used edge set. -/
theorem Walk.degree_eq (h : Walk ends u l s v) (hn : l.Nodup) (x : V) :
    degree ends l.toFinset x + (if u = x then 1 else 0) =
      2 * s.count x + (if v = x then 1 else 0) := by
  induction h with
  | nil => simp [degree]
  | @cons e l s u v w he _ ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    specialize ih hnd
    have hne' : e ∉ l.toFinset := by simpa using hne
    have hc : (u :: s).count x = s.count x + (if u = x then 1 else 0) := by
      simp [List.count_cons]
    rw [List.toFinset_cons, degree, sum_insert hne',hc]
    unfold degree at ih
    rcases he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> omega

theorem Walk.even (h : Walk ends u l s u) (hn : l.Nodup) (x : V) :
    Even (degree ends l.toFinset x) := by
  refine ⟨s.count x,?_⟩
  have hh := h.degree_eq hn x
  omega

theorem Simple.degree_cases (h : Simple ends A) (x : V) :
    degree ends A x = 0 ∨ degree ends A x = 2 := by
  obtain ⟨u,l,s,hw,_,hn,rfl,hs⟩ := h
  have hh := hw.degree_eq hn x
  have hc := List.nodup_iff_count_le_one.mp hs x
  omega

/-- If all incident edges at the terminal vertex were used, that vertex
is the starting vertex. This holds for any such trail. -/
theorem Walk.closed (h : Walk ends u l s v) (hn : l.Nodup)
    (ha : l.toFinset ⊆ A) (he : ∀ y, Even (degree ends A y))
    (hstop : ∀ e ∈ A, Inc ends e v → e ∈ l) : u = v := by
  have hd : degree ends l.toFinset v = degree ends A v := by
    apply sum_subset ha
    intro e hA hne
    have hni : ¬ Inc ends e v := fun hi => hne (List.mem_toFinset.mpr (hstop _ hA hi))
    simp only [Inc,not_or] at hni
    simp [hni.1,hni.2]
  obtain ⟨j,hj⟩ := he v
  have hh := h.degree_eq hn v
  by_contra hne
  rw [hd,hj,if_neg hne,if_pos rfl] at hh
  omega

omit [DecidableEq V] in
/-- Start along a specified edge and continue until no incident unused
edge remains. Every extension adds a fresh edge from the finite set. -/
theorem maximal_trail (ends : E → V × V) (he : e ∈ A) :
    ∃ (l : List E) (s : List V) (v : V),
      Walk ends (ends e).1 l s v ∧ l.Nodup ∧ l.toFinset ⊆ A ∧
      (∃ r, l = e :: r) ∧ (∀ f ∈ A, Inc ends f v → f ∈ l) := by
  classical
  let P := fun n : ℕ => ∃ (l : List E) (s : List V) (v : V),
    Walk ends (ends e).1 l s v ∧ l.Nodup ∧ l.toFinset ⊆ A ∧
    (∃ r, l = e :: r) ∧ l.length = n
  have h₁ : P 1 := by
    refine ⟨[e],[(ends e).1],(ends e).2,Walk.cons (Or.inl ⟨rfl,rfl⟩)
      (Walk.nil _),by simp,?_,⟨[],rfl⟩,rfl⟩
    simpa using he
  have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨_,he⟩
  obtain ⟨l,s,v,hw,hn,ha,hr,hl⟩ := Nat.findGreatest_spec hpos h₁
  refine ⟨l,s,v,hw,hn,ha,hr,?_⟩
  intro f hf hinc
  by_contra hnew
  obtain ⟨y,hy⟩ := hinc.step
  have hd : (l ++ [f]).Nodup :=
    List.nodup_append_comm.mpr (by simp [hnew,hn])
  have hsub : (l ++ [f]).toFinset ⊆ A := by
    intro g hg
    rcases List.mem_append.mp (List.mem_toFinset.mp hg) with hg|hg
    · exact ha (List.mem_toFinset.mpr hg)
    · exact (List.mem_singleton.mp hg).symm ▸ hf
  have hp : P (l ++ [f]).length := by
    refine ⟨l ++ [f],s ++ [v],y,hw.snoc hy,hd,hsub,?_,rfl⟩
    obtain ⟨r,rfl⟩ := hr
    exact ⟨r ++ [f],rfl⟩
  have hle := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hd] at hle
  have hb := Nat.le_findGreatest hle hp
  rw [List.length_append,List.length_singleton] at hb
  omega

theorem closed_trail (ends : E → V × V) (ha : A.Nonempty)
    (he : ∀ v, Even (degree ends A v)) :
    ∃ (u : V) (l : List E) (s : List V),
      Walk ends u l s u ∧ l ≠ [] ∧ l.Nodup ∧ l.toFinset ⊆ A := by
  obtain ⟨e,hmem⟩ := ha
  obtain ⟨l,s,v,hw,hn,hsub,⟨r,rfl⟩,hstop⟩ := maximal_trail ends hmem
  have hv := hw.closed hn hsub he hstop
  subst v
  exact ⟨_,_,_,hw,List.cons_ne_nil _ _,hn,hsub⟩

end Paper.RouteCycle
