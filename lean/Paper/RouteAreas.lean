import Paper.ContourSplitArea
import Paper.ContourShapePlane

/-!
# Bounding rectangles of physical contours (S11)

Vertices lie on integer grid lines. A cell indexed by its lower left
corner lies in the bounding rectangle precisely when its coordinates
belong to the two half-open ranges of the trace. For a closed walk
each range is traversed at least twice. No alignment of the gates or
signed-area estimate enters this argument.
-/

set_option autoImplicit false

namespace Paper.RouteAreas
open ContourSplit ContourSplit.Winding ContourShape Finset
open FinalLayer (Point)

variable {W : Finset Point} {C : Finset Edge} {l : List Vertex} {p : Vertex}

def lower (f : Vertex → ℤ) : List Vertex → ℤ
  | [] => 0
  | [a] => f a
  | a :: b :: t => min (f a) (lower f (b :: t))

def upper (f : Vertex → ℤ) : List Vertex → ℤ
  | [] => 0
  | [a] => f a
  | a :: b :: t => max (f a) (upper f (b :: t))

def travel (f : Vertex → ℤ) : List Vertex → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (f a - f b).natAbs + travel f (b :: t)

theorem bounds (f : Vertex → ℤ) (hp : p ∈ l) :
    lower f l ≤ f p ∧ f p ≤ upper f l := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
    cases t with
    | nil => simp only [List.mem_singleton] at hp; simp [hp,lower,upper]
    | cons b t =>
      rw [lower,upper]
      rcases List.mem_cons.mp hp with rfl|ht
      · exact ⟨min_le_left ..,le_max_left ..⟩
      · exact ⟨(min_le_right ..).trans (ih ht).1,(ih ht).2.trans (le_max_right ..)⟩

theorem endpoints (h : l ≠ []) : start l ∈ l ∧ finish l ∈ l := by
  cases l with
  | nil => contradiction
  | cons a l =>
    exact ⟨List.mem_cons_self ..,by simp [finish,List.getLastD]⟩

/-- Closing the coordinate projection by a segment from its last value
to its first makes the total travel at least twice the projected range. -/
theorem twice_span (f : Vertex → ℤ) (l : List Vertex) :
    2 * (upper f l - lower f l) ≤ (travel f l : ℤ) + (f (start l)-f (finish l)).natAbs := by
  induction l with
  | nil => simp [upper,lower,travel,start,finish]
  | cons a t ih =>
    cases t with
    | nil => simp [upper,lower,travel,start,finish]
    | cons b t =>
      have h := endpoints (show b :: t ≠ [] by simp)
      have hb := bounds f h.1
      have ht := bounds f h.2
      have he : finish (a :: b :: t) = finish (b :: t) := rfl
      rw [upper,lower,travel,he]
      change 2 * _ ≤ _ + ((f a - _).natAbs : ℤ)
      change 2 * _ ≤ _ + ((f b - _).natAbs : ℤ) at ih
      change _ ≤ f b ∧ f b ≤ _ at hb
      omega

theorem travel_eq (hc : List.Chain' step l) :
    travel Prod.fst l + travel Prod.snd l = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      obtain ⟨hab,hc⟩ := List.chain'_cons.mp hc
      specialize ih hc
      unfold step at hab
      rw [travel,travel]
      simp only [List.length_cons] at ih ⊢
      omega

def rectangle (l : List Vertex) : Finset Vertex :=
  Ico (lower Prod.fst l) (upper Prod.fst l) ×ˢ Ico (lower Prod.snd l) (upper Prod.snd l)

theorem rectangle_card (l : List Vertex) :
    (rectangle l).card = (upper Prod.fst l - lower Prod.fst l).toNat *
      (upper Prod.snd l - lower Prod.snd l).toNat := by
  rw [rectangle,card_product,Int.card_Ico,Int.card_Ico]

theorem rectangle_perimeter (hc : List.Chain' step l) (he : finish l = start l) :
    2 * ((upper Prod.fst l - lower Prod.fst l).toNat +
        (upper Prod.snd l - lower Prod.snd l).toNat) ≤ l.length - 1 := by
  have hx := twice_span Prod.fst l
  have hy := twice_span Prod.snd l
  rw [he,sub_self,Int.natAbs_zero] at hx hy
  rw [← travel_eq hc]
  omega

theorem rectangle_area (hc : List.Chain' step l) (he : finish l = start l) :
    16 * (rectangle l).card ≤ (l.length - 1)^2 := by
  have h := Nat.pow_le_pow_left (rectangle_perimeter hc he) 2
  rw [rectangle_card]
  refine le_trans ?_ h
  generalize (upper Prod.fst l - lower Prod.fst l).toNat = x
  generalize (upper Prod.snd l - lower Prod.snd l).toNat = y
  rw [← Nat.cast_le (α := ℤ)]
  push_cast
  nlinarith only [sq_nonneg ((x : ℤ) - y)]

private theorem band_witness {r i j : ℤ} (h : lineSum l (band r i j) ≠ 0) :
    ∃ u ∈ l, ∃ v ∈ l, band r i j u v ≠ 0 := by
  induction l with
  | nil => simp [lineSum,pairs] at h
  | cons a t ih =>
    cases t with
    | nil => simp [lineSum,pairs] at h
    | cons b t =>
      rw [lineSum_step] at h
      by_cases hab : band r i j a b = 0
      · rw [hab,zero_add] at h
        obtain ⟨u,hu,v,hv,hne⟩ := ih h
        exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,hne⟩
      · exact ⟨a,by simp,b,by simp,hab⟩

private theorem separates {u v : Vertex} (f : Vertex → ℤ) {x : ℤ}
    (hu : u ∈ l) (hv : v ∈ l) (h : mark (f u) x - mark (f v) x ≠ 0) :
    ∃ a ∈ l, ∃ b ∈ l, f a ≤ x ∧ x < f b := by
  by_cases h₁ : f u ≤ x
  · exact ⟨u,hu,v,hv,h₁,lt_of_not_ge fun h₂ => h (by simp [mark,h₁,h₂])⟩
  · exact ⟨v,hv,u,hu,by by_contra h₂; exact h (by simp [mark,h₁,h₂]),lt_of_not_ge h₁⟩

/-- A nonzero winding forces vertices on both sides of every line
through the interior of the cell parallel to a coordinate axis. -/
theorem straddles (hw : wind l p.1 p.2 ≠ 0) (b : Bool) :
    ∃ u ∈ l, ∃ v ∈ l, axis b u ≤ axis b p ∧ axis b p < axis b v := by
  obtain ⟨u,hu,v,hv,h⟩ := band_witness hw
  unfold Winding.band at h
  cases b
  · exact separates Prod.snd hu (endpoints (List.ne_nil_of_mem hu)).1 (right_ne_zero_of_mul h)
  · exact separates Prod.fst hu hv (left_ne_zero_of_mul h)

theorem wind_in_rectangle (hw : wind l p.1 p.2 ≠ 0) : p ∈ rectangle l := by
  rw [rectangle,mem_product,mem_Ico,mem_Ico]
  obtain ⟨u,hu,v,hv,hx,hx'⟩ := straddles hw true
  obtain ⟨u',hu',v',hv',hy,hy'⟩ := straddles hw false
  exact ⟨⟨(bounds Prod.fst hu).1.trans hx,hx'.trans_le (bounds Prod.fst hv).2⟩,
    (bounds Prod.snd hu').1.trans hy,hy'.trans_le (bounds Prod.snd hv').2⟩

theorem enclosed_rectangle (W : Finset Point) (l : List Vertex) :
    (enclosed W l).image pos ⊆ rectangle l := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact wind_in_rectangle (level_mem (P := (· ≠ 0)) hx)

theorem loop_rectangle (hl : Loop W C l) :
    (enclosed W l).image pos ⊆ rectangle l ∧ 16 * (rectangle l).card ≤ C.card ^ 2 := by
  rw [hl.card_edges]
  exact ⟨enclosed_rectangle _ _,rectangle_area hl.chain hl.closed⟩

theorem loop_area (hl : Loop W C l) : 16 * (enclosed W l).card ≤ C.card ^ 2 := by
  have hi : Function.Injective pos := by
    intro a b e
    simpa [Prod.ext_iff,pos] using e
  rw [← card_image_of_injective _ hi]
  exact (Nat.mul_le_mul_left 16 (card_le_card (loop_rectangle hl).1)).trans (loop_rectangle hl).2

end Paper.RouteAreas
