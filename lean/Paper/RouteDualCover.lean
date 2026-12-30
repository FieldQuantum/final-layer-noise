import Paper.RouteDualRegion

/-!
# SM 1364. Every point off the primal drawing has one face label

The frame and all internal grid lines are part of the primal graph.
Consequently a point in the complement is exterior or lies strictly
inside a unique elementary square. The diagonal test distinguishes
the two open triangles when applicable.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve
noncomputable section

variable {n : ℕ} {V : Finset Point} {p q x y : Point} {z : Plane} {f g : Face}
  {tag : Option Point} {t : ℝ}

private theorem split_coord (hl : 0 ≤ t) (hu : t ≤ (n:ℝ)-1) :
    (∃ i : ℕ, i < n ∧ t = i) ∨ (∃ i : ℕ, i+1 < n ∧ i < t ∧ t < i+1) := by
  have hf := Nat.floor_le hl
  rcases hf.eq_or_lt with he|he
  · left
    refine ⟨⌊t⌋₊,?_,he.symm⟩
    have h : (⌊t⌋₊:ℝ) < n := by linarith
    exact_mod_cast h
  right
  refine ⟨⌊t⌋₊,?_,he,Nat.lt_floor_add_one t⟩
  have h : (⌊t⌋₊:ℝ)+1 < n := by linarith
  exact_mod_cast h

private theorem next_coord (i : ℕ) (t : ℝ) :
    coordSegment i (i+1) (t-i) = t := by
  unfold coordSegment
  push_cast
  ring

theorem free_point (h : ¬OnGrid n V z) (he : z ∉ region n none) :
    ∃ p, cell n p ∧ Interior p z := by
  simp only [region,Set.mem_setOf_eq,not_or,not_lt] at he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he
  rcases split_coord h₁ h₃ with ⟨i,hi,hx⟩|⟨i,hi,hx⟩ <;>
    rcases split_coord h₂ h₄ with ⟨j,hj,hy⟩|⟨j,hj,hy⟩
  · exact (h (.inl ⟨(i,j),grid_mem.mpr ⟨hi,hj⟩,Prod.ext hx.symm hy.symm⟩)).elim
  · apply False.elim
    apply h
    refine .inr ⟨(i,j),grid_mem.mpr ⟨hi,by omega⟩,(i,j+1),grid_mem.mpr ⟨hi,hj⟩,
      .inl ⟨by simp,by simp [side,touch]; omega⟩,z.2-j,by linarith,by linarith,?_⟩
    exact Prod.ext ((fixed_coord i _).trans hx.symm) (next_coord j _)
  · apply False.elim
    apply h
    refine .inr ⟨(i,j),grid_mem.mpr ⟨by omega,hj⟩,(i+1,j),grid_mem.mpr ⟨hi,hj⟩,
      .inl ⟨by simp,by simp [side,touch]; omega⟩,z.1-i,by linarith,by linarith,?_⟩
    exact Prod.ext (next_coord i _) ((fixed_coord j _).trans hy.symm)
  exact ⟨(i,j),⟨hi,hj⟩,hx,hy⟩

theorem region_covers (hv : V ⊆ grid n) (h : ¬OnGrid n V z) :
    ∃ f, valid n V f ∧ z ∈ region n f := by
  by_cases he : z ∈ region n none
  · exact ⟨none,trivial,he⟩
  obtain ⟨p,hp,hz⟩ := free_point h he
  by_cases hd : divided V p
  · obtain ⟨x,y,hd,rfl⟩ := hd
    have hn := mt (divided_on_grid hv hd hz).mpr h
    rcases lt_or_gt_of_ne hn with hr|hr
    · exact ⟨some (_,some (elbow x y)),(divided_faces hv hd _).mpr (.inl rfl),hz,hr⟩
    exact ⟨some (_,some (elbow y x)),(divided_faces hv hd _).mpr (.inr rfl),hz,
      by linarith only [hr,complementary hd z]⟩
  exact ⟨some (p,none),⟨hp,hd⟩,hz⟩

theorem region_clear (hv : V ⊆ grid n) (hf : valid n V f) (hz : z ∈ region n f) :
    ¬OnGrid n V z := by
  obtain _|⟨p,_|a⟩ := f
  · intro hg
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := grid_bounds hg
    exact hz.elim (not_lt.mpr h₁) fun h => h.elim (not_lt.mpr h₃)
      fun h' => h'.elim (not_lt.mpr h₂) (not_lt.mpr h₄)
  · exact square_clear hz hf.2
  obtain ⟨_,⟨x,y,hd,rfl⟩,ha,hm⟩ := hf
  intro hg
  have hr := (divided_on_grid hv hd hz.1).mp hg
  rcases (outside_corners hd ha).mp hm with rfl|rfl
  · exact hz.2.ne hr
  · exact hz.2.ne (by linarith only [hr,complementary hd z])

private theorem bounded_inside (hf : valid n V (some (p,tag)))
    (hz : z ∈ region n (some (p,tag))) : Interior p z ∧ z ∉ region n none := by
  have h : Interior p z ∧ cell n p := by
    cases tag
    · exact ⟨hz,hf.1⟩
    · exact ⟨hz.1,hf.1⟩
  obtain ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,h₅,h₆⟩ := h
  have h₇ : (p.1:ℝ)+1+1 ≤ n := by exact_mod_cast h₅
  have h₈ : (p.2:ℝ)+1+1 ≤ n := by exact_mod_cast h₆
  refine ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,?_⟩
  simp only [region,Set.mem_setOf_eq,not_or,not_lt]
  exact ⟨(Nat.cast_nonneg _).trans h₁.le,(Nat.cast_nonneg _).trans h₃.le,
    by linarith,by linarith⟩

theorem region_unique (hf : valid n V f) (hg : valid n V g)
    (hz : z ∈ region n f) (hw : z ∈ region n g) : f = g := by
  obtain _|⟨p,tag⟩ := f <;> obtain _|⟨q,tag'⟩ := g
  · rfl
  · exact ((bounded_inside hg hw).2 hz).elim
  · exact ((bounded_inside hf hz).2 hw).elim
  obtain rfl := interior_unique (bounded_inside hf hz).1 (bounded_inside hg hw).1
  cases tag <;> cases tag'
  · rfl
  · exact (hf.2 hg.2.1).elim
  · exact (hg.2 hf.2.1).elim
  obtain ⟨_,⟨x,y,hd,rfl⟩,ha,ha'⟩ := hf
  rcases (outside_corners hd ha).mp ha' with rfl|rfl <;>
    rcases (outside_corners hd hg.2.2.1).mp hg.2.2.2 with rfl|rfl
  · rfl
  · exact False.elim (by linarith only [hz.2,hw.2,complementary hd z])
  · exact False.elim (by linarith only [hz.2,hw.2,complementary hd z])
  · rfl

end
end Paper.RouteDual
