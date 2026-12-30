import Paper.ContourWalkArc

/-!
# Unoriented physical area and parity

These statements use the original signed area of the vertex trace and
are independent of the orientation used later when counting roots.
-/
set_option autoImplicit false

namespace Paper.ContourWalk
open ContourSplit DepthCount DepthCount.Walk

variable {m : Fin 4} {p q : Vertex} {e d : Dart} {l : List Dart} {C : Finset Edge}
    {W : Finset FinalLayer.Point} {v : List Vertex} {θ : ℝ}

theorem returning_area_abs (h : Walkable m l) (hr : Runs p l q)
    {b : Bool} (hy : Y b p = Y b q) : 8 * (signed p l q).natAbs ≤ l.length^2 := by
  have hu := (word_xy h hr b).2
  have hv := (word_xy h.back hr.back b).2
  rw [hy,sub_self] at hu hv
  have hp := arc_area hu
  have hn := arc_area hv
  rw [word_area h hr hy,word_length] at hp
  rw [word_area h.back hr.back hy.symm,signed_back h hy,word_length,back_length] at hn
  rw [← Nat.cast_le (α := ℤ),Nat.cast_mul,Nat.cast_pow]
  omega

theorem closed_area_abs (h : Walkable m l) (hr : Runs p l p) :
    16 * (signed p l p).natAbs ≤ l.length^2 := by
  obtain ⟨hx,hy⟩ := word_xy h hr false
  obtain ⟨hx',hy'⟩ := word_xy h.back hr.back false
  rw [sub_self] at hx hy hx' hy'
  have hp := loop_area hx hy
  have hn := loop_area hx' hy'
  rw [word_loop_area h hr,word_length] at hp
  rw [word_loop_area h.back hr.back,integral_back h,word_length,back_length] at hn
  rw [signed_closed,← Nat.cast_le (α := ℤ),Nat.cast_mul,Nat.cast_pow]
  omega

theorem physical_loop_bound (h : C ∈ catalogue W m θ) (hl : Loop W C v) :
    16 * (ContourSplit.area v).natAbs ≤ C.card^2 := by
  have hw := walkable_of_catalogue h hl.toTrace
  have hr := runs_pairs v
  have he : edges (pairs v) = C := hl.support
  rw [hl.closed] at hr
  rw [physical_area,hl.closed,← he,hw.card]
  exact closed_area_abs hw hr

theorem physical_arc_bound (h : C ∈ catalogue W m θ) (ha : Arc W C v)
    (hs : straight W (start v) (finish v)) : 8 * (ContourSplit.area v).natAbs ≤ C.card^2 := by
  have hw := walkable_of_catalogue h ha.toTrace
  have he : edges (pairs v) = C := ha.support
  rw [physical_area,← he,hw.card]
  rcases hs with h₁ | h₂
  · exact returning_area_abs hw (runs_pairs v) (b := false) h₁.1
  · exact returning_area_abs hw (runs_pairs v) (b := true) h₂.1

theorem horizontal_end (hr : Runs p l q) {b : Bool}
    (hh : ∀ e ∈ l, Y b e.1 = Y b e.2) : Y b p = Y b q := by
  induction l generalizing p with
  | nil =>
    rw [runs_nil] at hr
    rw [hr]
  | cons e l ih =>
    obtain ⟨hp,ht⟩ := runs_cons.mp hr
    rw [← hp,hh e (List.mem_cons_self ..)]
    exact ih ht (fun d hd => hh d (List.mem_cons_of_mem _ hd))

theorem horizontal_even (h : Walkable m l) (hr : Runs p l q)
    (hp : allowed m p) (hq : allowed m q)
    (hh : ∀ e ∈ l, Y (DepthGeometry.fixedAxis m) e.1 = Y (DepthGeometry.fixedAxis m) e.2) :
    Even l.length := by
  have hi := index_eq (word (DepthGeometry.fixedAxis m) l)
  obtain ⟨hx,hy⟩ := word_xy h hr (DepthGeometry.fixedAxis m)
  rw [horizontal_end hr hh,sub_self] at hy
  rw [word_length,hx,hy] at hi
  unfold allowed at hp hq
  rw [Nat.even_iff]
  cases hb : DepthGeometry.fixedAxis m <;>
    simp only [hb,column,X,Bool.false_eq_true,if_false,if_true] at hp hq hi <;> omega

/-- A horizontal run between vertical steps has allowed columns at both ends. -/
theorem run_between_vertical (h : Walkable m l) (hr : Runs e.2 l d.1)
    (he : legal m e) (hd : legal m d)
    (he' : column m e.1 = column m e.2) (hd' : column m d.1 = column m d.2)
    (hh : ∀ z ∈ l, Y (DepthGeometry.fixedAxis m) z.1 = Y (DepthGeometry.fixedAxis m) z.2) :
    Even l.length :=
  horizontal_even h hr (legal_swap he |>.2 he'.symm) (hd.2 hd') hh

end Paper.ContourWalk
