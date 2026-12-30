import Paper.ContourWalkRoute

/-!
# Signed areas under translation, reversal and change of root

Only horizontal and vertical edges are used. The discrete product rule is
therefore exact, and rotation of a returning walk preserves its area.
-/
set_option autoImplicit false

namespace Paper.ContourWalk
open ContourSplit DepthCount DepthCount.Walk.Dir

def term (b : Bool) (e : Dart) := -Y b e.1 * (X b e.2 - X b e.1)

def integral (b : Bool) (l : List Dart) : ℤ := (l.map (term b)).sum

def signed (p : Vertex) (l : List Dart) (q : Vertex) : ℤ :=
  integral false l + p.2 * (q.1 - p.1)

variable {m : Fin 4} {p q z : Vertex} {b : Bool} {e : Dart} {l t : List Dart}

@[simp] theorem integral_nil (b : Bool) : integral b [] = 0 := rfl

@[simp] theorem integral_cons (b : Bool) (e : Dart) (l : List Dart) :
    integral b (e :: l) = term b e + integral b l := by simp [integral]

@[simp] theorem integral_append (b : Bool) (l t : List Dart) :
    integral b (l ++ t) = integral b l + integral b t := by simp [integral]

theorem integral_swap (b : Bool) (l t : List Dart) :
    integral b (t ++ l) = integral b (l ++ t) := by simp [add_comm]

theorem step_parallel (h : step e.1 e.2) (b : Bool) :
    X b e.2 = X b e.1 ∨ Y b e.2 = Y b e.1 := by
  have := step_XY b h
  omega

theorem term_swap (h : step e.1 e.2) (b : Bool) : term b e.swap = -term b e := by
  unfold term
  simp only [Prod.fst_swap,Prod.snd_swap]
  rcases step_parallel h b with h | h <;> rw [h] <;> ring

theorem integral_back (h : Walkable m l) (b : Bool) :
    integral b (back l) = -integral b l := by
  induction l with
  | nil => simp [back]
  | cons e l ih =>
    rw [back_cons,integral_append,ih h.tail,integral_cons,integral_nil,integral_cons,
      term_swap h.head.1]
    ring

theorem integral_rotate (h : Walkable m l) (hr : Runs p l q) :
    integral true l = integral false l + q.1*q.2 - p.1*p.2 := by
  induction l generalizing p with
  | nil =>
    rw [runs_nil] at hr
    simp [hr]
  | cons e l ih =>
    obtain ⟨he,ht⟩ := runs_cons.mp hr
    rw [integral_cons,integral_cons,ih h.tail ht,← he]
    have hs := h.head.1
    unfold step at hs
    have hdir : e.1.1 = e.2.1 ∨ e.1.2 = e.2.2 := by omega
    simp only [term,X,Y,Bool.false_eq_true,if_false,if_true]
    rcases hdir with hd | hd <;> rw [hd] <;> ring

theorem translated (hr : Runs p l q) (z : Vertex) :
    (l.map fun e => -(e.1.2-z.2) * (e.2.1-e.1.1)).sum =
      integral false l + z.2 * (q.1-p.1) := by
  induction l generalizing p with
  | nil =>
    rw [runs_nil] at hr
    simp [hr]
  | cons e l ih =>
    obtain ⟨he,ht⟩ := runs_cons.mp hr
    rw [List.map_cons,List.sum_cons,integral_cons,ih ht,← he]
    simp only [term,X,Y,Bool.false_eq_true,if_false]
    ring

theorem physical_area (v : List Vertex) :
    area v = signed (start v) (pairs v) (finish v) :=
  translated (runs_pairs v) (start v)

theorem signed_closed (p : Vertex) (l : List Dart) :
    signed p l p = integral false l := by simp [signed]

theorem signed_back (h : Walkable m l) (hy : Y b p = Y b q) :
    signed q (back l) p = -signed p l q := by
  unfold signed
  rw [integral_back h]
  cases b <;> simp [Y] at hy <;> rw [hy] <;> ring

theorem area_cons (d : Walk.Dir) (w : Walk.Path) :
    Walk.area (d :: w) = Walk.area w - Walk.y w * dx d := by
  cases d <;> simp [Walk.area,dx]

theorem word_area_formula (h : Walkable m l) (hr : Runs p l q) (b : Bool) :
    Walk.area (word b l) = integral b l + Y b p * (X b q - X b p) := by
  induction l using List.reverseRecOn generalizing q with
  | nil =>
    rw [runs_nil] at hr
    simp [word,Walk.area,hr]
  | append_singleton l e ih =>
    obtain ⟨ht,hq⟩ := runs_snoc.mp hr
    rw [word_snoc,area_cons,ih h.init ht,(dir_spec b h.last.1).1,
      (word_xy h.init ht b).2,integral_append,integral_cons,integral_nil,← hq,term]
    ring

theorem word_area (h : Walkable m l) (hr : Runs p l q) (hy : Y b p = Y b q) :
    Walk.area (word b l) = signed p l q := by
  rw [word_area_formula h hr,signed]
  cases b
  · rfl
  · rw [integral_rotate h hr]
    simp only [X,Y,if_true] at hy ⊢
    rw [hy]
    ring

theorem word_loop_area (h : Walkable m l) (hr : Runs p l p) (b : Bool) :
    Walk.area (word b l) = integral false l := by
  rw [word_area h hr rfl,signed_closed]

end Paper.ContourWalk
