import Paper.ContourWalkFrame
import Mathlib.Data.List.Induction

/-!
# Routes with a specified start and finish

Working with lists of directed edges makes changing the root of a loop
and reversing the traversal exact list operations. The eventual count
uses each undirected edge set only once.
-/
set_option autoImplicit false

namespace Paper.ContourWalk
open ContourSplit DepthCount DepthCount.Walk DepthCount.Walk.Dir

def Runs : Vertex → List Dart → Vertex → Prop
  | a, [], b => a = b
  | a, e :: l, b => e.1 = a ∧ Runs e.2 l b

def back (l : List Dart) : List Dart := l.reverse.map Prod.swap

def word (b : Bool) (l : List Dart) : Path := (l.map (dir b)).reverse

def edges (l : List Dart) : Finset Edge := (l.map bond).toFinset

variable {m : Fin 4} {a p q z : Vertex} {b : Bool} {e : Dart} {l t : List Dart}

@[simp] theorem runs_nil : Runs p [] q ↔ p = q := Iff.rfl

@[simp] theorem runs_cons : Runs p (e :: l) q ↔ e.1 = p ∧ Runs e.2 l q := Iff.rfl

@[simp] theorem runs_one : Runs p [e] q ↔ e.1 = p ∧ e.2 = q := Iff.rfl

theorem runs_append : Runs p (l ++ t) q ↔ ∃ z, Runs p l z ∧ Runs z t q := by
  induction l generalizing p with
  | nil => simp
  | cons e l ih =>
    simp only [List.cons_append,runs_cons,ih]
    exact ⟨fun ⟨he,z,h₁,h₂⟩ => ⟨z,⟨he,h₁⟩,h₂⟩,fun ⟨z,⟨he,h₁⟩,h₂⟩ => ⟨he,z,h₁,h₂⟩⟩

theorem Runs.append (h : Runs p l z) (ht : Runs z t q) : Runs p (l ++ t) q :=
  runs_append.mpr ⟨z,h,ht⟩

theorem runs_snoc : Runs p (l ++ [e]) q ↔ Runs p l e.1 ∧ e.2 = q := by
  rw [runs_append]
  constructor
  · rintro ⟨z,h,h₁,h₂⟩
    exact ⟨h₁.symm ▸ h,h₂⟩
  · exact fun ⟨h,he⟩ => ⟨e.1,h,rfl,he⟩

@[simp] theorem back_cons : back (e :: l) = back l ++ [e.swap] := by
  simp [back]

@[simp] theorem back_back : back (back l) = l := by
  simp [back,List.map_reverse,Function.comp_def]

@[simp] theorem back_length : (back l).length = l.length := by simp [back]

theorem Runs.back (h : Runs p l q) : Runs q (ContourWalk.back l) p := by
  induction l generalizing p with
  | nil => exact (runs_nil.mp h).symm
  | cons e l ih =>
    obtain ⟨he,ht⟩ := runs_cons.mp h
    rw [back_cons,runs_snoc]
    exact ⟨ih ht,he⟩

theorem Runs.endpoint (h : Runs p l q) (h' : Runs p l z) : q = z := by
  induction l generalizing p with
  | nil => exact (runs_nil.mp h).symm.trans h'
  | cons e l ih => exact ih (runs_cons.mp h).2 (runs_cons.mp h').2

theorem runs_pairs (v : List Vertex) : Runs (start v) (pairs v) (finish v) := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    cases v with
    | nil => rfl
    | cons q v => exact ⟨rfl,ih⟩

@[simp] theorem word_length (b : Bool) (l : List Dart) : (word b l).length = l.length := by
  simp [word]

@[simp] theorem word_snoc (b : Bool) (l : List Dart) (e : Dart) :
    word b (l ++ [e]) = dir b e :: word b l := by simp [word]

@[simp] theorem word_cons (b : Bool) (e : Dart) (l : List Dart) :
    word b (e :: l) = word b l ++ [dir b e] := by simp [word]

@[simp] theorem bond_swap (e : Dart) : bond e.swap = bond e := Sym2.eq_swap

@[simp] theorem map_bond_back (l : List Dart) :
    (back l).map bond = (l.map bond).reverse := by
  simp [back,List.map_reverse,Function.comp_def]

@[simp] theorem edges_back (l : List Dart) : edges (back l) = edges l := by simp [edges]

theorem edges_swap (l t : List Dart) : edges (t ++ l) = edges (l ++ t) := by
  simp [edges,Finset.union_comm]

theorem edge_mem (he : e ∈ l) : bond e ∈ edges l := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)

structure Walkable (m : Fin 4) (l : List Dart) : Prop where
  law : ∀ e ∈ l, legal m e
  distinct : (l.map bond).Nodup

theorem Walkable.card (h : Walkable m l) : (edges l).card = l.length := by
  rw [edges,List.toFinset_card_of_nodup h.distinct,List.length_map]

theorem walkable_of_catalogue {W : Finset FinalLayer.Point} {θ : ℝ}
    {C : Finset Edge} (h : C ∈ catalogue W m θ) {v : List Vertex} (ht : Trace C v) :
    Walkable m (pairs v) := by
  refine ⟨fun e he => legal_catalogue h ?_,ht.distinct⟩
  rw [← ht.support]
  exact edge_mem he

theorem Walkable.back (h : Walkable m l) : Walkable m (ContourWalk.back l) := by
  refine ⟨?_,by rw [map_bond_back,List.nodup_reverse]; exact h.distinct⟩
  intro e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  exact legal_swap (h.law d (List.mem_reverse.mp hd))

theorem Walkable.swap (h : Walkable m (l ++ t)) : Walkable m (t ++ l) := by
  refine ⟨fun e he => h.law e ?_,?_⟩
  · rw [List.mem_append, or_comm, ← List.mem_append]
    exact he
  · rw [List.map_append, List.nodup_append_comm, ← List.map_append]
    exact h.distinct

theorem Walkable.head (h : Walkable m (e :: l)) : legal m e :=
  h.law _ (List.mem_cons_self ..)

theorem Walkable.tail (h : Walkable m (e :: l)) : Walkable m l :=
  ⟨fun d hd => h.law d (List.mem_cons_of_mem _ hd), (List.nodup_cons.mp h.distinct).2⟩

theorem Walkable.init (h : Walkable m (l ++ [e])) : Walkable m l := h.swap.tail

theorem Walkable.last (h : Walkable m (l ++ [e])) : legal m e := h.swap.head

theorem Walkable.last_fresh (h : Walkable m (l ++ [e])) : bond e ∉ edges l := by
  rw [edges,List.mem_toFinset]
  exact (List.nodup_cons.mp h.swap.distinct).1

theorem Walkable.different (h : Walkable m l) {e d : Dart} (he : e ∈ l)
    (hd : d ∈ l) (hh : bond e = bond d) : e = d :=
  List.inj_on_of_nodup_map h.distinct he hd hh

theorem Walkable.no_opposite (h : Walkable m l) (he : e ∈ l) : e.swap ∉ l := by
  intro hd
  have heq := h.different hd he (bond_swap e)
  have hs := (h.law e he).1
  have hh : e.2 = e.1 := congrArg Prod.fst heq
  simp [step,hh] at hs

theorem Walkable.disjoint (h : Walkable m l) : List.Disjoint l (ContourWalk.back l) := by
  intro d hd hd'
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd'
  exact h.no_opposite (List.mem_reverse.mp he) hd

theorem Walkable.no_turn (h : Walkable m (l ++ [e])) (hr : Runs p l e.1) (b : Bool) :
    (word b l).head? ≠ some (opp (dir b e)) := by
  cases l using List.reverseRecOn with
  | nil => simp [word]
  | append_singleton t d =>
    rw [word_snoc,List.head?_cons,ne_eq,Option.some.injEq]
    intro hh
    have he := (runs_snoc.mp hr).2
    have hs := h.init.last.1
    have ht := h.last.1
    have hd : d.1 = e.2 := by
      apply opposite (b := b) (p := e.1) (he ▸ hs) ht
      change dir b (d.1,e.1) = opp (dir b e)
      rw [← he]
      exact hh
    apply h.last_fresh
    have hde : d = e.swap := Prod.ext hd he
    rw [← bond_swap e,← hde]
    exact edge_mem (by simp)

theorem word_xy (h : Walkable m l) (hr : Runs p l q) (b : Bool) :
    x (word b l) = X b q - X b p ∧ y (word b l) = Y b q - Y b p := by
  induction l using List.reverseRecOn generalizing q with
  | nil =>
    rw [runs_nil] at hr
    simp [word,x,y,hr]
  | append_singleton l e ih =>
    obtain ⟨ht,rfl⟩ := runs_snoc.mp hr
    obtain ⟨ix,iy⟩ := ih h.init ht
    obtain ⟨hx,hy⟩ := dir_spec b h.last.1
    rw [word_snoc]
    cases hd : dir b e <;> rw [hd] at hx hy <;>
      simp only [x,y,ix,iy,dx,dy] at hx hy ⊢ <;> omega

theorem word_mem (h : Walkable m l) (hr : Runs p l q) (b : Bool) :
    word b l ∈ paths (mode m b p) l.length := by
  induction l using List.reverseRecOn generalizing q with
  | nil => simp [word,paths]
  | append_singleton l e ih =>
    have ht := (runs_snoc.mp hr).1
    obtain ⟨ix,iy⟩ := word_xy h.init ht b
    rw [word_snoc,List.length_append,List.length_singleton,mem_paths]
    exact ⟨ih h.init ht,permission h.last ix iy,h.no_turn ht b⟩

theorem word_injective (h : Walkable m l) (hr : Runs p l q)
    (h' : Walkable m t) (hr' : Runs p t z) (he : word b l = word b t) : l = t := by
  have hh : l.map (dir b) = t.map (dir b) := by
    simpa [word] using congrArg List.reverse he
  clear he
  induction l generalizing p t with
  | nil =>
    cases t with
    | nil => rfl
    | cons => contradiction
  | cons e l ih =>
    cases t with
    | nil => contradiction
    | cons d t =>
      obtain ⟨hd,hw⟩ := List.cons.inj hh
      obtain ⟨hp,ht⟩ := runs_cons.mp hr
      obtain ⟨hp',ht'⟩ := runs_cons.mp hr'
      have he : e = d := by
        have hh := hp.trans hp'.symm
        apply Prod.ext hh
        apply dir_inj (b := b) h.head.1 (hh.symm ▸ h'.head.1)
        change dir b e = dir b (e.1,d.2)
        rw [hh]
        exact hd
      subst d
      exact congrArg (List.cons e) (ih h.tail ht h'.tail ht' hw)

theorem word_directed (h : Walkable m (e :: l)) (hr : Runs p (e :: l) q) (b : Bool) :
    word b (e :: l) ∈ directedSet (mode m b p) (dir b e) (e :: l).length := by
  rw [mem_directedSet]
  exact ⟨word_mem h hr b,by simp⟩

theorem word_normal_last (h : Walkable m (l ++ [e])) (hx : X b e.1 = X b e.2) :
    normalLast (word b (l ++ [e])) = true := by
  rw [word_snoc]
  have he := (dir_spec b h.last.1).1
  rw [hx,sub_self] at he
  cases hd : dir b e <;> rw [hd] at he <;> first | rfl | contradiction

theorem endpoint_distance (h : Walkable m l) (hr : Runs p l q) :
    (p.1-q.1).natAbs ≤ l.length ∧ (p.2-q.2).natAbs ≤ l.length := by
  have hx := x_le (word false l)
  have hy := y_le (word false l)
  have ht := hv (word false l)
  obtain ⟨ix,iy⟩ := word_xy h hr false
  rw [word_length] at ht
  simp only [X,Y,Bool.false_eq_true,if_false] at ix iy
  omega

end Paper.ContourWalk
