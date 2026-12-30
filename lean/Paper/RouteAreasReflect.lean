import Paper.RouteAreas

/-!
# Reflection in the closing face of an arc

Reflect both the grid vertices and the unit squares. The lower left
corner of the reflected square is offset by one along the normal.
The return journey follows the reflected trace in reverse, omitting
the repeated endpoint at the join. Its winding at a cell is the sum
of the original windings at that cell and its mirror image.
-/

set_option autoImplicit false

namespace Paper.RouteAreas
open ContourSplit ContourSplit.Winding ContourShape Finset

variable {b : Bool} {z : ℤ} {l : List Vertex} {u v : Vertex}

def mirror (b : Bool) (z : ℤ) (p : Vertex) : Vertex :=
  line b (2*z - axis b p) (axis (!b) p)

def mirrorCell (b : Bool) (z : ℤ) (p : Vertex) : Vertex :=
  line b (2*z - 1 - axis b p) (axis (!b) p)

theorem mirror_on_face (h : axis b u = z) : mirror b z u = u := by
  rw [mirror,show 2*z - axis b u = axis b u by omega,line_axis]

theorem mirrorCell_twice (b : Bool) (z : ℤ) : Function.Involutive (mirrorCell b z) := by
  intro p
  simp [mirrorCell]

theorem mirror_back (huv : step u v) (b : Bool) (z : ℤ) :
    step (mirror b z v) (mirror b z u) := by
  unfold step at *
  cases b <;> simp only [mirror,line,axis,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,↓reduceIte] <;> omega

def doubled (b : Bool) (z : ℤ) (l : List Vertex) : List Vertex :=
  l ++ (l.dropLast.map (mirror b z)).reverse

theorem doubled_cons (b : Bool) (z : ℤ) (a c : Vertex) (l : List Vertex) :
    doubled b z (a :: c :: l) = (a :: doubled b z (c :: l)) ++ [mirror b z a] := by
  simp [doubled,List.append_assoc]

theorem doubled_length (b : Bool) (z : ℤ) (l : List Vertex) :
    (doubled b z l).length - 1 = 2 * (l.length - 1) := by
  simp only [doubled,List.length_append,List.length_reverse,List.length_map,List.length_dropLast]
  omega

theorem doubled_start (b : Bool) (z : ℤ) (l : List Vertex) :
    start (doubled b z l) = start l := by
  cases l <;> rfl

theorem doubled_finish (hn : l ≠ []) (hf : axis b (finish l) = z) :
    finish (doubled b z l) = mirror b z (start l) := by
  cases l with
  | nil => contradiction
  | cons a t =>
    cases t with
    | nil => exact (mirror_on_face hf).symm
    | cons c t =>
      rw [doubled_cons]
      exact List.getLastD_concat (l := a :: doubled b z (c :: t))

theorem doubled_closed (hn : l ≠ []) (hs : axis b (start l) = z) (hf : axis b (finish l) = z) :
    finish (doubled b z l) = start (doubled b z l) := by
  rw [doubled_finish hn hf,mirror_on_face hs,doubled_start]

private theorem chain_end (hn : l ≠ []) (hc : List.Chain' step l) (hu : step (finish l) u) :
    List.Chain' step (l ++ [u]) := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact List.chain'_cons.mpr ⟨hu,by simp⟩
    | cons c t =>
      obtain ⟨hac,hc⟩ := List.chain'_cons.mp hc
      exact List.chain'_cons.mpr ⟨hac,ih (by simp) hc hu⟩

theorem doubled_chain (hc : List.Chain' step l) (hf : axis b (finish l) = z) :
    List.Chain' step (doubled b z l) := by
  induction l with
  | nil => simp [doubled]
  | cons a t ih =>
    cases t with
    | nil => simp [doubled]
    | cons c t =>
      obtain ⟨hac,hc⟩ := List.chain'_cons.mp hc
      rw [doubled_cons]
      refine chain_end (by simp) (List.chain'_cons.mpr ⟨hac,ih hc hf⟩) ?_
      change step (finish (doubled b z (c :: t))) _
      rw [doubled_finish (l := c :: t) (by simp) hf]
      exact mirror_back hac b z

private theorem mark_reflect (x z i : ℤ) : mark (2*z-x) i = 1 - mark x (2*z-1-i) := by
  unfold mark
  split_ifs <;> omega

private theorem band_back (huv : step u v) (base i j : ℤ) :
    Winding.band base i j v u = - Winding.band base i j u v := by
  have hd : u.1 = v.1 ∨ u.2 = v.2 := by unfold step at huv; omega
  rcases hd with hx|hy
  · simp [Winding.band,hx]
  · simp only [Winding.band,hy]; ring

theorem reflected_step (huv : step u v) {base : ℤ} (hbase : b = false → base = z)
    (p : Vertex) :
    Winding.band base p.1 p.2 (mirror b z v) (mirror b z u) =
      Winding.band base (mirrorCell b z p).1 (mirrorCell b z p).2 u v := by
  have hvu : step v u := by unfold step at *; omega
  rw [band_back (mirror_back hvu b z)]
  cases b
  · have hh := hbase rfl
    subst base
    change -((mark u.1 p.1 - mark v.1 p.1) * (mark (2*z-u.2) p.2 - mark z p.2)) =
      (mark u.1 p.1 - mark v.1 p.1) * (mark u.2 (2*z-1-p.2) - mark z (2*z-1-p.2))
    have hz := mark_reflect z z p.2
    rw [show 2*z-z = z by omega] at hz
    rw [mark_reflect,hz]
    ring
  · change -((mark (2*z-u.1) p.1 - mark (2*z-v.1) p.1) * (mark u.2 p.2 - mark base p.2)) =
      (mark u.1 (2*z-1-p.1) - mark v.1 (2*z-1-p.1)) * (mark u.2 p.2 - mark base p.2)
    rw [mark_reflect,mark_reflect]
    ring

private theorem lineSum_end (hn : l ≠ []) (u : Vertex) (f : Vertex → Vertex → ℤ) :
    lineSum (l ++ [u]) f = lineSum l f + f (finish l) u := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => simp [lineSum,pairs,finish]
    | cons c t =>
      rw [List.cons_append,List.cons_append,lineSum_step,lineSum_step,
        ← List.cons_append,ih (by simp),← add_assoc]
      rfl

private theorem reflected_sum (hc : List.Chain' step l) (hf : axis b (finish l) = z)
    {base : ℤ} (hbase : b = false → base = z) (p : Vertex) :
    lineSum (doubled b z l) (Winding.band base p.1 p.2) =
      lineSum l (Winding.band base p.1 p.2) +
      lineSum l (Winding.band base (mirrorCell b z p).1 (mirrorCell b z p).2) := by
  induction l with
  | nil => simp [lineSum,pairs,doubled]
  | cons a t ih =>
    cases t with
    | nil => simp [lineSum,pairs,doubled]
    | cons c t =>
      obtain ⟨hac,hc⟩ := List.chain'_cons.mp hc
      have he : finish (a :: doubled b z (c :: t)) = mirror b z c :=
        doubled_finish (l := c :: t) (by simp) hf
      rw [doubled_cons,lineSum_end (by simp),he,reflected_step hac hbase,
        lineSum_step _ a c t,lineSum_step _ a c t]
      have h₀ (f : Vertex → Vertex → ℤ) :
          lineSum (a :: doubled b z (c :: t)) f = f a c + lineSum (doubled b z (c :: t)) f :=
        lineSum_step _ _ _ _
      rw [h₀,ih hc hf]
      ring

theorem doubled_wind (hc : List.Chain' step l) (hs : axis b (start l) = z)
    (hf : axis b (finish l) = z) (p : Vertex) :
    wind (doubled b z l) p.1 p.2 =
      wind l p.1 p.2 + wind l (mirrorCell b z p).1 (mirrorCell b z p).2 := by
  unfold wind
  rw [doubled_start]
  exact reflected_sum hc hf (by rintro rfl; exact hs) p

end Paper.RouteAreas
