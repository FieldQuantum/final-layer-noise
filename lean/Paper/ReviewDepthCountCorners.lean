import Paper.ReviewDepthCountIntervals

/-!
# Four translated corners of a slice

A neighbourhood of each original corner is an intersection of two
translated half-planes. Only the common endpoint contributes to the
difference between convex and concave counts in that neighbourhood.
-/
set_option autoImplicit false

namespace Paper.ContourShape.Corners

open Finset Paper.DepthGeometry Paper.ContourSplit
open scoped Classical
noncomputable section

variable {ℓ : ℕ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {s t i j : ℤ} {b e c : Bool}

def tip (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (b e c : Bool) :=
  endpoint V I a ⟨!b,c⟩ e

theorem tip_zone (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (b e c : Bool) :
    zone V a b e (tip V I a b e c) := by
  simp only [tip,endpoint,Bool.not_not,zone]
  cases e
  · exact lower_bounds _ _ _ _ _
  · exact upper_bounds _ _ _ _ _

theorem zone.in_side (h : Slice ℓ V I a) (hz : zone V a b e s) :
    s ∈ side V b := by
  have := h.room b
  have := depth_nonneg a b
  rw [side,mem_Icc]
  unfold zone at hz
  split at hz <;> omega

theorem zone.not_mid (hz : zone V a b e s) : ¬middle V a b s := by
  unfold middle
  unfold zone at hz
  split at hz <;> omega

theorem zone.unique (h : Slice ℓ V I a) (hz : zone V a b e s) (hu : zone V a b c s) :
    e = c := by
  have := h.room b
  cases e <;> cases c <;> simp [zone] at hz hu ⊢ <;> omega

theorem zone.of_side (hs : s ∈ side V b) (hm : ¬middle V a b s) :
    ∃ e, zone V a b e s := by
  rw [side,mem_Icc] at hs
  unfold middle at hm
  by_cases he : s ≤ foot V b + depth a b
  · exact ⟨false,hs.1,he⟩
  · exact ⟨true,by change top V b - depth a b ≤ s ∧ s ≤ top V b; omega⟩

theorem zone.collar (hz : zone V a b e s) (hi : i = s ∨ i = s-1)
    (ho : foot V b ≤ i ∧ i < top V b) : Collar V a ⟨b,e⟩ i := by
  refine ⟨ho.1,ho.2,?_⟩
  cases e <;> simp [zone] at hz ⊢ <;> omega

theorem tip_inside (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (b c : Bool) :
    foot V b ≤ tip V I a b false c ∧ tip V I a b true c ≤ top V b := by
  exact ⟨(tip_zone V I a b false c).1,(tip_zone V I a b true c).2⟩

theorem corner_seen (h : Slice ℓ V I a) (he : zone V a true e s) (hc : zone V a false c t)
    (hi : i = s ∨ i = s-1) (hj : j = t ∨ j = t-1) :
    seen (active V I a) (i,j) =
      flag (tip V I a true false c ≤ i ∧ i < tip V I a true true c) *
      flag (tip V I a false false e ≤ j ∧ j < tip V I a false true e) := by
  have heq : cell (active V I a) (i,j) ↔
      (tip V I a true false c ≤ i ∧ i < tip V I a true true c) ∧
      (tip V I a false false e ≤ j ∧ j < tip V I a false true e) := by
    change cell _ (line true i j) ↔ _
    rw [line_cell]
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨(h.corner_band (hc.collar hj hy.outer)).mp hx,
        (h.corner_band (he.collar hi hx.outer)).mp hy⟩
    · rintro ⟨hx,hy⟩
      have := tip_inside V I a true c
      have := tip_inside V I a false e
      exact ⟨(h.corner_band (hc.collar hj (by omega))).mpr hx,
        (h.corner_band (he.collar hi (by omega))).mpr hy⟩
  unfold seen flag
  split_ifs <;> first | omega | tauto

theorem corner_occupied (h : Slice ℓ V I a) (he : zone V a true e s)
    (hc : zone V a false c t) :
    occupied (active V I a) (s,t) =
    pair (tip V I a true false c) (tip V I a true true c) s *
      pair (tip V I a false false e) (tip V I a false true e) t := by
  rw [occupied]
  simp only
  rw [corner_seen h he hc (.inl rfl) (.inl rfl),corner_seen h he hc (.inr rfl) (.inl rfl),
    corner_seen h he hc (.inl rfl) (.inr rfl),corner_seen h he hc (.inr rfl) (.inr rfl)]
  unfold pair
  ring

private theorem turn_mul {m n : ℤ} (hm : 0 ≤ m ∧ m ≤ 2) (hn : 0 ≤ n ∧ n ≤ 2) :
    turn (m*n) = flag (m = 1 ∧ n = 1) := by
  obtain ⟨hm,hmm⟩ := hm
  obtain ⟨hn,hnn⟩ := hn
  interval_cases m <;> interval_cases n <;> decide

private theorem tip_range (h : Slice ℓ V I a) (b c : Bool) :
    tip V I a b false c < tip V I a b true c := by
  have hl := tip_zone V I a b false c
  have hu := tip_zone V I a b true c
  have := h.room b
  simp [zone] at hl hu
  omega

theorem corner_pair (h : Slice ℓ V I a) (he : zone V a b e s) (c : Bool) :
    pair (tip V I a b false c) (tip V I a b true c) s = 1 ↔ s = tip V I a b e c := by
  rw [pair_one (tip_range h b c)]
  constructor
  · rintro (rfl|rfl) <;> rw [zone.unique h he (tip_zone ..)]
  · intro hs
    cases e <;> tauto

def cornerTerm (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (s t : ℤ) (e c : Bool) :=
  flag (s = tip V I a true e c ∧ t = tip V I a false c e)

def cornersAt (V : Box) (I : Finset Incidence) (a : Bool → ℕ) (s t : ℤ) :=
  ∑ e : Bool, ∑ c : Bool, cornerTerm V I a s t e c

theorem corner_turn (h : Slice ℓ V I a) (he : zone V a true e s) (hc : zone V a false c t) :
    turn (occupied (active V I a) (s,t)) = cornersAt V I a s t := by
  rw [corner_occupied h he hc,turn_mul (pair_range ..) (pair_range ..),cornersAt,
    sum_eq_single_of_mem e (mem_univ _)]
  · rw [sum_eq_single_of_mem c (mem_univ _)]
    · simp only [cornerTerm,flag,corner_pair h he c,corner_pair h hc e]
    · intro d _ hd
      apply if_neg
      intro hd'
      apply hd
      exact zone.unique h (hd'.2.symm ▸ tip_zone _ _ _ _ _ _) hc
  · intro d _ hd
    apply sum_eq_zero
    intro f _
    apply if_neg
    intro hd'
    apply hd
    exact zone.unique h (hd'.1.symm ▸ tip_zone _ _ _ _ _ _) he

theorem corner_middle (hm : middle V a true s ∨ middle V a false t) :
    cornersAt V I a s t = 0 := by
  apply sum_eq_zero
  intro e _
  apply sum_eq_zero
  intro c _
  apply if_neg
  rintro ⟨rfl,rfl⟩
  exact hm.elim (tip_zone V I a true e c).not_mid (tip_zone V I a false c e).not_mid

end
end Paper.ContourShape.Corners
