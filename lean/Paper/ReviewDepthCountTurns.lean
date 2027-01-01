import Paper.ReviewDepthCountPerimeter

/-!
# The two exposed directions at a genuine turn

The local side profile excludes diagonally touching squares. The four
sites at a vertex are monotone along one of the two axes, even where two
cut sides meet. In particular every turn has exactly two incident edges.
-/
set_option autoImplicit false

namespace Paper.ContourShape.Corners

open Finset Paper.DepthGeometry Paper.ContourSplit
open FinalLayer (Point)
open scoped Classical
noncomputable section

def ordered (A B C D : Prop) : Prop :=
  ((A → B) ∧ (C → D)) ∨ ((B → A) ∧ (D → C))

def simple (q : Quad) : Prop :=
  ordered q.1 q.2.1 q.2.2.1 q.2.2.2 ∨ ordered q.1 q.2.2.1 q.2.1 q.2.2.2

theorem simple_turn (q : Quad) (h : simple q)
    (hx : ∃ e, (true,e) ∈ outside q) (hy : ∃ e, (false,e) ∈ outside q) :
    (degree q = 1 ∨ degree q = 3) ∧ (outside q).card = 2 := by
  rcases q with ⟨a,b,c,d⟩
  revert h hx hy
  unfold simple ordered
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {W : Finset Point} {v : Vertex} {b e c : Bool} {s t : ℤ}

theorem middle_order (h : Slice ℓ V I a) (ht : middle V a (!b) t) (s : ℤ) :
    let W := active V I a
    ordered (cell W (line b s t)) (cell W (line b (s-1) t))
      (cell W (line b s (t-1))) (cell W (line b (s-1) (t-1))) := by
  have ht₁ (z : ℤ) : band V I a (!b) z t := band.inner (by unfold middle at ht; omega)
  have ht₂ (z : ℤ) : band V I a (!b) z (t-1) := band.inner (by unfold middle at ht; omega)
  simp only [line_cell,ht₁,ht₂,and_true,ordered]
  unfold band
  have := h.room b
  have := lower_bounds V I a b t
  have := lower_bounds V I a b (t-1)
  have := upper_bounds V I a b t
  have := upper_bounds V I a b (t-1)
  omega

theorem corner_order (h : Slice ℓ V I a) (he : zone V a true e s)
    (hc : zone V a false c t) :
    let W := active V I a
    ordered (cell W (s,t)) (cell W (s-1,t)) (cell W (s,t-1)) (cell W (s-1,t-1)) := by
  have aux (i j : ℤ) (hi : i = s ∨ i = s-1) (hj : j = t ∨ j = t-1) :
      cell (active V I a) (i,j) ↔
      (tip V I a true false c ≤ i ∧ i < tip V I a true true c) ∧
      (tip V I a false false e ≤ j ∧ j < tip V I a false true e) := by
    have hh := corner_seen h he hc hi hj
    unfold seen flag at hh
    split_ifs at hh <;> first | omega | tauto
  dsimp only
  rw [aux s t (.inl rfl) (.inl rfl),aux _ _ (.inr rfl) (.inl rfl),
    aux _ _ (.inl rfl) (.inr rfl),aux _ _ (.inr rfl) (.inr rfl)]
  unfold ordered
  tauto

theorem simple_at (h : Slice ℓ V I a) (hv : v ∈ vertices V) :
    simple (quad (active V I a) v) := by
  rcases v with ⟨s,t⟩
  rcases mem_product.mp hv with ⟨hs,ht⟩
  simp only [simple,quad,decide_eq_true_eq]
  by_cases hm : middle V a true s
  · exact .inr (middle_order (b:=false) h hm t)
  by_cases hn : middle V a false t
  · exact .inl (middle_order (b:=true) h hn s)
  obtain ⟨_,he⟩ := zone.of_side hs hm
  obtain ⟨_,hc⟩ := zone.of_side ht hn
  exact .inl (corner_order h he hc)

theorem turn_in_box (hv : v ∈ turns (active V I a)) : v ∈ vertices V := by
  obtain ⟨t,e,ht,he⟩ := (mem_turns.mp hv).1.cross
  obtain ⟨hn,hw⟩ := line_cell.mp he.1
  have h₁ := hn.outer
  have h₂ := hw.outer
  rw [vertices,mem_product,side,side,mem_Icc,mem_Icc]
  cases e <;> simp [axis,inward] at ht h₁ h₂ <;> omega

theorem outside_of_hit (hv : hit W b v) : ∃ e, (!b,e) ∈ outside (quad W v) := by
  obtain ⟨t,ht,he⟩ := hv
  rcases ht with rfl|rfl
  · exact ⟨false,faceAt_iff.mp (by simpa [faceAt,inward] using he)⟩
  · exact ⟨true,faceAt_iff.mp (by simpa [faceAt,inward] using he)⟩

theorem turn_degree (h : Slice ℓ V I a) (hv : v ∈ turns (active V I a)) :
    let W := active V I a
    (occupied W v = 1 ∨ occupied W v = 3) ∧ (outside (quad W v)).card = 2 := by
  obtain ⟨hx,hy⟩ := mem_turns.mp hv
  simpa only [degree_eq] using simple_turn _ (simple_at h (turn_in_box hv))
    (outside_of_hit hy) (outside_of_hit hx)

theorem turns_eq (h : Slice ℓ V I a) :
    turns (active V I a) = convex V (active V I a) ∪ concave V (active V I a) := by
  ext v
  rw [mem_union,convex,concave,mem_filter,mem_filter]
  constructor
  · intro hv
    exact or_iff_not_imp_left.mpr fun ha =>
      ⟨turn_in_box hv,(turn_degree h hv).1.resolve_left (fun he => ha ⟨turn_in_box hv,he⟩)⟩
  · rintro (⟨_,hp⟩|⟨_,hp⟩)
    · exact is_turn (.inl hp)
    · exact is_turn (.inr hp)

theorem starts_at_most_two (h : Slice ℓ V I a) (v : Vertex) :
    ((starts V I a).filter fun p => p.1 = v).card ≤ 2 := by
  by_cases hv : v ∈ turns (active V I a)
  · have := starts_at h v
    have := (turn_degree h hv).1
    omega
  · have hn : occupied (active V I a) v ≠ 1 ∧ occupied (active V I a) v ≠ 3 :=
      ⟨fun e => hv (is_turn (.inl e)),fun e => hv (is_turn (.inr e))⟩
    by_cases hm : occupied (active V I a) v = 2
    · exact (starts_at h v).2.1 hm |>.trans (by decide)
    · have he : (starts V I a).filter (fun p => p.1 = v) = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        rintro ⟨u,x⟩ hp
        obtain ⟨hp,hv'⟩ := mem_filter.mp hp
        change u = v at hv'
        subst u
        have ha := h.mem_starts.mp hp
        obtain ⟨b,e,z,t,hx⟩ := ha.ray_cases
        have hd : rayAt v (b,e) = (v,x) := by
          have h₀ : v = line b z t := congrArg Prod.fst hx
          rw [hx,h₀]
          simp [rayAt]
        have hi : (b,e) ∈ inside (quad (active V I a) v) :=
          arm_iff.mp (by rwa [hd])
        have aux (q : Quad) (d : D) (h : d ∈ inside q) :
            degree q = 2 ∨ degree q = 3 := by
          rcases q with ⟨a,b,c,d'⟩
          revert h d
          cases a <;> cases b <;> cases c <;> cases d' <;> decide +kernel
        have ht := aux _ _ hi
        rw [degree_eq] at ht
        tauto
      simp [he]

end
end Paper.ContourShape.Corners
