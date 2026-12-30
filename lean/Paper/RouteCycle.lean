import Paper.RouteCycleDegrees
import Paper.RouteCycleTrail

/-!
# Simple cycles and exterior cuts

A shortest nonempty closed part of the trail has no repeated departure
vertex. At an exterior visit the walk is rotated to start there. No
interior joint of the resulting linear edge sequence uses the exterior.
-/
set_option autoImplicit false
namespace Paper.RouteCycle
open Finset

variable {V E : Type*} {ends : E → V × V} {u v x : V}
  {l : List E} {s : List V} {A C : Finset E}

/-- Split before the departure from a specified vertex. -/
theorem Walk.split_departure (h : Walk ends u l s v) (hx : x ∈ s) :
    ∃ (a b : List E) (p q : List V), l = a ++ b ∧ s = p ++ x :: q ∧ b ≠ [] ∧
      Walk ends u a p x ∧ Walk ends x b (x :: q) v := by
  induction h with
  | nil => simp at hx
  | @cons e l s u v w he hw ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨[],e :: l,[],s,rfl,rfl,List.cons_ne_nil _ _,Walk.nil _,Walk.cons he hw⟩
    obtain ⟨a,b,p,q,rfl,rfl,hb,ha,hc⟩ := ih hx
    exact ⟨e :: a,b,u :: p,q,rfl,rfl,hb,Walk.cons he ha,hc⟩

/-- A repeated departure determines a strictly shorter closed subwalk. -/
theorem Walk.shorter (h : Walk ends u l s v) (hr : ¬ s.Nodup) :
    ∃ (x : V) (r : List E) (t : List V), Walk ends x r t x ∧
      r ≠ [] ∧ List.IsInfix r l ∧ r.length < l.length := by
  induction h with
  | nil => simp at hr
  | @cons e l s u v w he hw ih =>
    by_cases hx : u ∈ s
    · obtain ⟨a,b,p,q,rfl,_,hb,ha,_⟩ := hw.split_departure hx
      refine ⟨u,e :: a,u :: p,Walk.cons he ha,List.cons_ne_nil _ _,⟨[],b,rfl⟩,?_⟩
      have hh := List.length_pos_iff.mpr hb
      simp only [List.length_cons,List.length_append]
      omega
    obtain ⟨x,r,t,hc,hne,hi,hl⟩ :=
      ih (fun hnd => hr (List.nodup_cons.mpr ⟨hx,hnd⟩))
    exact ⟨x,r,t,hc,hne,List.infix_cons hi,Nat.lt_succ_of_lt hl⟩

/-- Among contiguous closed pieces of a closed walk, take one of
minimum positive length. It has distinct departure vertices. -/
theorem Walk.shortest (h : Walk ends u l s u) (hn : l ≠ []) :
    ∃ (x : V) (r : List E) (t : List V), Walk ends x r t x ∧
      r ≠ [] ∧ List.IsInfix r l ∧ t.Nodup ∧
      ∀ (y : V) (b : List E) (q : List V), Walk ends y b q y →
        b ≠ [] → List.IsInfix b l → r.length ≤ b.length := by
  classical
  let P := fun n : ℕ => ∃ (x : V) (r : List E) (t : List V),
    Walk ends x r t x ∧ r ≠ [] ∧ List.IsInfix r l ∧ r.length = n
  have hp : ∃ n, P n := ⟨_,u,l,s,h,hn,⟨[],[],by simp⟩,rfl⟩
  obtain ⟨x,r,t,hw,hr,hi,hl⟩ := Nat.find_spec hp
  have hm (y : V) (b : List E) (q : List V) (hc : Walk ends y b q y)
      (hb : b ≠ []) (hbi : List.IsInfix b l) : r.length ≤ b.length := by
    rw [hl]
    exact Nat.find_min' hp ⟨y,b,q,hc,hb,hbi,rfl⟩
  refine ⟨x,r,t,hw,hr,hi,?_,hm⟩
  by_contra hnd
  obtain ⟨y,b,q,hc,hb,hbi,hlt⟩ := hw.shorter hnd
  exact Nat.not_le.mpr hlt (hm y b q hc hb (hbi.trans hi))

/-- Every finite nonempty even multigraph has a simple cycle. The
two incidences of a loop and each parallel edge are retained. -/
theorem simple_cycle [DecidableEq V] [DecidableEq E] (ends : E → V × V)
    (hA : A.Nonempty) (he : ∀ v, Even (degree ends A v)) :
    ∃ C ⊆ A, C.Nonempty ∧ (∀ v, Even (degree ends C v)) ∧ Simple ends C := by
  obtain ⟨u,l,s,hw,hne,hn,hsub⟩ := closed_trail ends hA he
  obtain ⟨x,r,t,hc,hr,hi,ht,_⟩ := hw.shortest hne
  have hd := hn.sublist hi.sublist
  refine ⟨r.toFinset,?_,?_,hc.even hd,⟨x,r,t,hc,hr,hd,rfl,ht⟩⟩
  · intro e he
    exact hsub (List.mem_toFinset.mpr (hi.subset (List.mem_toFinset.mp he)))
  · obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil r hr
    exact ⟨e,List.mem_toFinset.mpr he⟩

theorem Walk.chain_avoiding (h : Walk ends u l s v) (hx : x ∉ s.tail) :
    l.Chain' (fun e f => ∃ y, y ≠ x ∧ Inc ends e y ∧ Inc ends f y) := by
  induction h with
  | nil => exact List.chain'_nil
  | cons he hw ih =>
    cases hw with
    | nil => exact List.chain'_singleton _
    | cons hf _ =>
      simp only [List.tail_cons,List.mem_cons,not_or] at hx
      exact List.chain'_cons.mpr
        ⟨⟨_,Ne.symm hx.1,he.right,hf.left⟩,ih hx.2⟩

/-- Rotate the closed walk to the exterior vertex if it occurs, keeping
the two incidence lists in the same cyclic order. -/
theorem Simple.rotate [DecidableEq E] (h : Simple ends C) (ext : V) :
    ∃ (u : V) (l : List E) (s : List V), Walk ends u l s u ∧ l ≠ [] ∧
      l.Nodup ∧ l.toFinset = C ∧ s.Nodup ∧ ext ∉ s.tail ∧ (ext = u ∨ ext ∉ s) := by
  obtain ⟨u,l,s,hw,hne,hn,rfl,hs⟩ := h
  by_cases hx : ext ∈ s
  · obtain ⟨a,b,p,q,rfl,rfl,hbne,ha,hb⟩ := hw.split_departure hx
    have hd := List.nodup_append_comm.mp hs
    refine ⟨ext,b ++ a,(ext :: q) ++ p,hb.append ha,?_,List.nodup_append_comm.mp hn,
      ?_,hd,(List.nodup_cons.mp hd).1,Or.inl rfl⟩
    · simp [hbne]
    · rw [List.toFinset_append,List.toFinset_append,union_comm]
  exact ⟨u,l,s,hw,hne,hn,rfl,hs,fun h => hx (List.mem_of_mem_tail h),Or.inr hx⟩

/-- When the exterior has positive degree the linear sequence begins
by leaving it, ends by returning to it, and never visits it in between. -/
theorem Simple.exterior_walk [DecidableEq E] [DecidableEq V] (h : Simple ends C)
    {ext : V} (hd : 0 < degree ends C ext) :
    ∃ (l : List E) (s : List V), Walk ends ext l (ext :: s) ext ∧ ext ∉ s ∧
      l.Nodup ∧ l.toFinset = C ∧ s.Nodup ∧
      l.Chain' (fun e f => ∃ v, v ≠ ext ∧ Inc ends e v ∧ Inc ends f v) := by
  obtain ⟨u,l,s,hw,hne,hn,hl,hs,ht,hv⟩ := h.rotate ext
  have hx : ext = u := hv.resolve_right fun h0 => by
    have hh := hw.degree_eq hn ext
    rw [hl,List.count_eq_zero_of_not_mem h0] at hh
    omega
  subst u
  have hc := hw.chain_avoiding ht
  cases hw with
  | nil => exact (hne rfl).elim
  | cons he ha => exact ⟨_,_,Walk.cons he ha,ht,hn,hl,(List.nodup_cons.mp hs).2,hc⟩

/-- Start at the exterior vertex if it occurs and leave that joint
out of the edge chain. If there is no such visit any start works. -/
theorem Simple.open_sequence [DecidableEq E] (h : Simple ends C) (ext : V) :
    ∃ L : List E, L.Nodup ∧ L.toFinset = C ∧
      L.Chain' (fun e f => ∃ v, v ≠ ext ∧ Inc ends e v ∧ Inc ends f v) := by
  obtain ⟨_,l,_,hw,_,hn,hl,_,ht,_⟩ := h.rotate ext
  exact ⟨l,hn,hl,hw.chain_avoiding ht⟩

end Paper.RouteCycle
