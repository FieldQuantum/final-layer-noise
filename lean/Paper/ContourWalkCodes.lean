import Paper.ContourWalkIntegral
import Paper.DepthCountGrowth

/-!
# Counting contours by their rooted words

A code stores a starting vertex and a word of directions. The frame
is fixed by the class and by the starting vertex. Different contours
have disjoint sets of codes. Within a single contour, each distinct
directed starting edge contributes a different code.
-/
set_option autoImplicit false

namespace Paper.ContourWalk
open ContourSplit DepthCount DepthCount.Walk Finset

abbrev Code := Vertex × Path
abbrev Axis := Vertex → Bool

def frame (m : Fin 4) : Axis := fun _ => DepthGeometry.fixedAxis m

def Begins (m : Fin 4) (f : Axis) (C : Finset Edge) (e : Dart) (x : Code) : Prop :=
  ∃ (l : List Dart) (q : Vertex),
    Walkable m (e :: l) ∧ Runs x.1 (e :: l) q ∧
    word (f x.1) (e :: l) = x.2 ∧ edges (e :: l) = C

open scoped Classical in
noncomputable def codes (m : Fin 4) (f : Axis) (Q : Finset Code) (C : Finset Edge) :
    Finset Code := Q.filter fun x => ∃ e, Begins m f C e x

variable {m : Fin 4} {f : Axis} {Q : Finset Code} {C D : Finset Edge} {e d : Dart}
    {x : Code} {l : List Dart} {p q : Vertex} {k c : ℕ}

theorem Begins.unique (h : Begins m f C e x) (h' : Begins m f D d x) : e = d ∧ C = D := by
  obtain ⟨s,z,hs,hr,he,rfl⟩ := h
  obtain ⟨t,u,ht,hu,hg,rfl⟩ := h'
  have hw := word_injective hs hr ht hu (he.trans hg.symm)
  exact ⟨(List.cons.inj hw).1,congrArg edges hw⟩

theorem Begins.of_route (h : Walkable m (e :: l)) (hr : Runs p (e :: l) q)
    (he : edges (e :: l) = C) :
    Begins m f C e (p, word (f p) (e :: l)) :=
  ⟨l,q,h,hr,rfl,he⟩

theorem mem_codes : x ∈ codes m f Q C ↔ x ∈ Q ∧ ∃ e, Begins m f C e x := by
  classical
  exact mem_filter

theorem codes_lower (T : Finset Dart)
    (h : ∀ e ∈ T, ∃ x ∈ Q, Begins m f C e x) : T.card ≤ (codes m f Q C).card := by
  have hr (e : ↥T) : ∃ x : ↥(codes m f Q C), Begins m f C e.val x.val := by
    obtain ⟨x,hx,he⟩ := h e e.property
    exact ⟨⟨x,mem_codes.mpr ⟨hx,e,he⟩⟩,he⟩
  let g (e : ↥T) := (hr e).choose
  refine card_le_card_of_injective (f := g) ?_
  intro a b he
  have ha : Begins m f C a.val (g a).val := (hr a).choose_spec
  have hb : Begins m f C b.val (g b).val := (hr b).choose_spec
  rw [he] at ha
  exact Subtype.ext (ha.unique hb).1

theorem codes_sum (m : Fin 4) (f : Axis) (Q : Finset Code) (S : Finset (Finset Edge)) :
    (∑ C ∈ S, (codes m f Q C).card) ≤ Q.card := by
  have hd : S.toSet.PairwiseDisjoint (codes m f Q) := by
    intro C _ D _ hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,e,he⟩ := mem_codes.mp hx
    obtain ⟨_,d,hg⟩ := mem_codes.mp hy
    exact hne (he.unique hg).2
  rw [← card_biUnion hd]
  apply card_le_card
  intro x hx
  obtain ⟨C,_,h⟩ := mem_biUnion.mp hx
  exact (mem_codes.mp h).1

theorem codes_count (S : Finset (Finset Edge)) {n r : ℕ}
    (h : ∀ C ∈ S, n ≤ r * (codes m f Q C).card) :
    S.card * n ≤ r * Q.card := by
  calc
    S.card * n = ∑ _ ∈ S, n := by simp
    _ ≤ ∑ C ∈ S, r * (codes m f Q C).card := sum_le_sum h
    _ ≤ r * Q.card := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (codes_sum m f Q S)

def shortLoops (V : Finset Vertex) (c k : ℕ) : Finset Code := V ×ˢ loopSet c k

def ordinary (m : Fin 4) (f : Axis) (V : Finset Vertex) (c k : ℕ) : Finset Code :=
  V.biUnion fun p => (arcSet (mode m (f p) p) c k).image (Prod.mk p)

def directed (m : Fin 4) (p : Vertex) (d : Dir) (k : ℕ) : Finset Code :=
  (directedSet (mode m (frame m p) p) d k).image (Prod.mk p)

def longLoops (m : Fin 4) (V : Finset Vertex) (k : ℕ) : Finset Code :=
  V.biUnion fun p => directions.toFinset.biUnion fun d => directed m p d k

def fromEdges (m : Fin 4) (E : Finset Dart) (k : ℕ) : Finset Code :=
  E.biUnion fun e => directed m e.1 (dir (frame m e.1) e) k

theorem shortLoops_card (V : Finset Vertex) (c k : ℕ) :
    (shortLoops V c k).card = V.card * loopCount c k := card_product _ _

theorem ordinary_card (m : Fin 4) (f : Axis) (V : Finset Vertex) (c k : ℕ) :
    (ordinary m f V c k).card ≤ V.card * maxArcCount c k := by
  calc
    _ ≤ ∑ p ∈ V, ((arcSet (mode m (f p) p) c k).image (Prod.mk p)).card :=
      card_biUnion_le
    _ ≤ ∑ _ ∈ V, maxArcCount c k := sum_le_sum fun p _ =>
      card_image_le.trans (arc_le_max (mode m (f p) p) c k)
    _ = _ := by simp

theorem directed_card (m : Fin 4) (p : Vertex) (d : Dir) (k : ℕ) :
    ((directed m p d k).card : ℝ) ≤ (214/100 : ℝ)^k := by
  refine le_trans ?_ (directed_bound (mode m (frame m p) p) d k)
  exact Nat.cast_le.mpr card_image_le

theorem union_bound {α : Type*} {S : Finset α} {t : α → Finset Code} {r : ℝ}
    (h : ∀ a ∈ S, ((t a).card : ℝ) ≤ r) : ((S.biUnion t).card : ℝ) ≤ S.card * r := by
  refine (Nat.cast_le.mpr (card_biUnion_le (s := S) (t := t))).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum h).trans_eq (by simp)

theorem longLoops_card (m : Fin 4) (V : Finset Vertex) (k : ℕ) :
    ((longLoops m V k).card : ℝ) ≤ 4 * V.card * (214/100 : ℝ)^k := by
  rw [mul_comm (4:ℝ),mul_assoc]
  have h₄ : (4:ℝ) = directions.toFinset.card := by
    rw [List.toFinset_card_of_nodup (by decide : directions.Nodup)]
    norm_num [directions]
  rw [h₄]
  exact union_bound fun p _ => union_bound fun d _ => directed_card m p d k

theorem fromEdges_card (m : Fin 4) (E : Finset Dart) (k : ℕ) :
    ((fromEdges m E k).card : ℝ) ≤ E.card * (214/100 : ℝ)^k :=
  union_bound fun e _ => directed_card m e.1 (dir (frame m e.1) e) k

theorem directed_entry (h : Walkable m (e :: l)) (hr : Runs e.1 (e :: l) q)
    (he : edges (e :: l) = C) (hk : C.card = k) :
    ∃ x ∈ directed m e.1 (dir (frame m e.1) e) k, Begins m (frame m) C e x := by
  have hd := word_directed h hr (frame m e.1)
  rw [← h.card,he,hk] at hd
  exact ⟨_,mem_image_of_mem (Prod.mk e.1) hd,Begins.of_route h hr he⟩

theorem longLoops_entry {V : Finset Vertex} (h : Walkable m (e :: l))
    (hr : Runs e.1 (e :: l) q) (he : edges (e :: l) = C) (hk : C.card = k)
    (hv : e.1 ∈ V) : ∃ x ∈ longLoops m V k, Begins m (frame m) C e x := by
  obtain ⟨x,hx,hb⟩ := directed_entry h hr he hk
  have hdir (d : Dir) : d ∈ directions.toFinset := by cases d <;> simp [directions]
  exact ⟨x,mem_biUnion.mpr ⟨e.1,hv,mem_biUnion.mpr ⟨_,hdir _,hx⟩⟩,hb⟩

theorem fromEdges_entry {E : Finset Dart} (h : Walkable m (e :: l))
    (hr : Runs e.1 (e :: l) q) (he : edges (e :: l) = C) (hk : C.card = k)
    (hv : e ∈ E) : ∃ x ∈ fromEdges m E k, Begins m (frame m) C e x := by
  obtain ⟨x,hx,hb⟩ := directed_entry h hr he hk
  exact ⟨x,mem_biUnion.mpr ⟨e,hv,hx⟩,hb⟩

end Paper.ContourWalk
