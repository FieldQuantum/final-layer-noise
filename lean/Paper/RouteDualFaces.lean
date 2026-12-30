import Paper.RouteDualEnds

/-!
# SM 1361–1368. The precise face incidence relation

A bounded face is incident to a given primal edge exactly when it is a
valid square or triangle and contains both endpoints. A frame edge alone
is incident to the exterior. Thus the endpoint maps used for the dual
walk encode all faces of the augmented cell complex, including at the
boundary.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteCycle
open scoped Classical
noncomputable section

variable {n : ℕ} {V : Finset Point} {e f : Edge} {p x y : Point}

theorem side_face (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n) (hne : e.1 ≠ e.2)
    (hs : side e.1 e.2) (V : Finset Point) (p : Point) (tag : Option Point) :
    Inc (ends n V) e (some (p,tag)) ↔
      valid n V (some (p,tag)) ∧ vertex V p tag e.1 ∧ vertex V p tag e.2 := by
  rw [ends_inc hx hy hne hs]
  cases tag with
  | none =>
    by_cases hd : divided V p <;> simp [valid,vertex,hd,and_assoc]
  | some z =>
    by_cases hd : divided V p
    · simp only [hd,if_true,valid,vertex,Option.some.injEq,reduceCtorEq,false_or,true_and]
      constructor
      · rintro ⟨⟨hc,ha,hb⟩,rfl⟩
        have h := divided_crosses hd ha hb hne hs
        by_cases hm : e.1 ∈ V
        · rw [if_pos hm]
          exact ⟨⟨hc,hb,h.mp hm⟩,⟨ha,.inl hm⟩,⟨hb,.inr rfl⟩⟩
        · rw [if_neg hm]
          exact ⟨⟨hc,ha,hm⟩,⟨ha,.inr rfl⟩,⟨hb,.inl (not_not.mp (mt h.mpr hm))⟩⟩
      · rintro ⟨⟨hc,_,_⟩,⟨ha,h₁⟩,⟨hb,h₂⟩⟩
        refine ⟨⟨hc,ha,hb⟩,?_⟩
        split
        · next h => exact (h₂.resolve_left ((divided_crosses hd ha hb hne hs).mp h)).symm
        · next h => exact (h₁.resolve_left h).symm
    · simp [hd,valid]

theorem diagonal_base (h : diagonal V x y) (hx : corner p x) (hy : corner p y) :
    base x y = p := by
  obtain ⟨h₁,h₂⟩ := diagonal_ne h
  unfold corner at hx hy
  simp only [base,Prod.ext_iff]
  omega

private theorem not_side (h : diagonal V x y) : ¬ side x y :=
  fun hs => hs.2.elim (diagonal_ne h).1 (diagonal_ne h).2

theorem diagonal_faces (hv : V ⊆ grid n) (h : diagonal V e.1 e.2)
    (p : Point) (tag : Option Point) :
    Inc (allEnds n V) e (some (p,tag)) ↔
      valid n V (some (p,tag)) ∧ vertex V p tag e.1 ∧ vertex V p tag e.2 := by
  simp only [Inc,allEnds,if_neg (not_side h),Option.some.injEq,Prod.mk.injEq]
  have he : (base e.1 e.2 = p ∧ some (elbow e.1 e.2) = tag) ∨
      (base e.1 e.2 = p ∧ some (elbow e.2 e.1) = tag) ↔
      base e.1 e.2 = p ∧
        (tag = some (elbow e.1 e.2) ∨ tag = some (elbow e.2 e.1)) := by
    rw [← and_or_left,eq_comm (a := tag),eq_comm (a := tag)]
  rw [he,← divided_faces hv h]
  constructor
  · rintro ⟨rfl,hv'⟩
    exact ⟨hv',⟨(corners h _).mpr (.inl rfl),.inr (.inl h.2.1)⟩,
      ⟨(corners h _).mpr (.inr (.inl rfl)),.inr (.inl h.2.2.1)⟩⟩
  · rintro ⟨hv',ha,hb⟩
    have he' := diagonal_base h ha.1 hb.1
    exact ⟨he',he' ▸ hv'⟩

theorem bounded_inc (hv : V ⊆ grid n) (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n)
    (ha : augmented V e.1 e.2) (p : Point) (tag : Option Point) :
    Inc (allEnds n V) e (some (p,tag)) ↔
      valid n V (some (p,tag)) ∧ vertex V p tag e.1 ∧ vertex V p tag e.2 := by
  rcases ha with ⟨hn,hs⟩|hd
  · simpa only [Inc,allEnds,if_pos hs] using side_face hx hy hn hs V p tag
  · exact diagonal_faces hv hd p tag

theorem exterior_inc (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n)
    (ha : augmented V e.1 e.2) : Inc (allEnds n V) e none ↔ frame n e := by
  rcases ha with ⟨hn,hs⟩|hd
  · simpa only [Inc,allEnds,if_pos hs] using ends_exterior hx hy hn hs V
  · obtain ⟨h₁,h₂⟩ := diagonal_ne hd
    simp [Inc,allEnds,not_side hd,frame,h₁,h₂]

theorem distinct_faces (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n)
    (ha : augmented V e.1 e.2) : (allEnds n V e).1 ≠ (allEnds n V e).2 := by
  rcases ha with ⟨hn,hs⟩|hd
  · simpa only [allEnds,if_pos hs] using ends_distinct hx hy hn hs V
  · simp [allEnds,not_side hd,elbow,(diagonal_ne hd).1]

theorem successive_touch (hv : V ⊆ grid n) (he : e ∈ cut n V) (hf : f ∈ cut n V)
    {q : Face} (hq : q ≠ none) (h₁ : Inc (ends n V) e q) (h₂ : Inc (ends n V) f q) :
    touch e.1 f.1 := by
  obtain _ | ⟨p,tag⟩ := q
  · exact (hq rfl).elim
  exact corner_touch ((cut_inc hv he p tag).mp h₁).1.2.1 ((cut_inc hv hf p tag).mp h₂).1.2.1

end
end Paper.RouteDual
