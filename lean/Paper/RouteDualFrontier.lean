import Paper.RouteDualClosed
import Paper.RouteDualFaces

/-!
# SM 1364. Real boundary incidence for the augmented edges

A dual endpoint corresponds exactly to a complementary face whose
topological boundary contains the whole closed primal segment. This
checks the endpoint construction on side edges and on both possible
directions of a dividing diagonal.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve Paper.RouteCycle unitInterval
noncomputable section

variable {n : ℕ} {V : Finset Point} {p a x y z : Point} {e : Edge} {f : Face}
  {i j : ℕ} {tag : Option Point}

private theorem corner_offset (h₁ : i ≤ j) (h₂ : j ≤ i+1) : offset i j j = 0 := by
  rcases (show j = i ∨ j = i+1 by omega) with rfl|rfl <;> simp [offset]

theorem corner_radius (ha : corner p a) : radius p a (RouteBond.vertex a) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha
  simp only [radius,RouteBond.vertex,corner_offset h₁ h₂,corner_offset h₃ h₄,add_zero]

private theorem triangle_radius (hd : diagonal V x y) (ha : corner (base x y) a)
    (hn : a ∉ V) (hz : corner (base x y) z) :
    radius (base x y) a (RouteBond.vertex z) ≤ 1 ↔ z ∈ V ∨ a = z := by
  by_cases h : z ∈ V
  · have hr : radius (base x y) (elbow x y) (RouteBond.vertex z) = 1 := by
      rcases (inside_corners hd hz).mp h with rfl|rfl
      · rw [← (segment_ends z y).1]
        exact diagonal_radius hd _
      · rw [← (segment_ends x z).2]
        exact diagonal_radius hd _
    refine iff_of_true ?_ (.inl h)
    rcases (outside_corners hd ha).mp hn with rfl|rfl
    · exact hr.le
    · linarith only [hr,complementary hd (RouteBond.vertex z)]
  by_cases he : a = z
  · subst z
    exact iff_of_true (by rw [corner_radius ha]; norm_num) (.inr rfl)
  refine iff_of_false ?_ (not_or.mpr ⟨h,he⟩)
  rcases (outside_corners hd ha).mp hn with rfl|rfl <;>
    rcases (outside_corners hd hz).mp h with rfl|rfl
  · exact (he rfl).elim
  · linarith only [corner_radius hz,complementary hd (RouteBond.vertex (elbow y x))]
  · linarith only [corner_radius hz,complementary hd (RouteBond.vertex (elbow x y))]
  · exact (he rfl).elim

theorem box_vertex (p z : Point) : box p (RouteBond.vertex z) ↔ corner p z := by
  simp only [box,RouteBond.vertex,corner,and_assoc]
  norm_cast

theorem solid_vertex (hf : valid n V (some (p,tag))) (z : Point) :
    RouteBond.vertex z ∈ solid n (some (p,tag)) ↔ vertex V p tag z := by
  cases tag with
  | none => simp [solid,vertex,box_vertex]
  | some a =>
    obtain ⟨_,⟨x,y,hd,rfl⟩,ha,hn⟩ := hf
    simp only [solid,Set.mem_setOf_eq,box_vertex,vertex,reduceCtorEq,false_or,Option.some.injEq]
    exact and_congr_right fun hz => triangle_radius hd ha hn hz

private theorem exterior_coord (hi : i < n) (hj : j < n)
    (h : coordSegment i j (1/2) ≤ 0 ∨ (n:ℝ)-1 ≤ coordSegment i j (1/2)) :
    i = j ∧ (i = 0 ∨ i+1 = n) := by
  have h₁ : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  have h₂ : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  unfold coordSegment at h
  rcases h with h|h
  · have ha : (i:ℝ) = 0 := by linarith [Nat.cast_nonneg i (α := ℝ),Nat.cast_nonneg j (α := ℝ)]
    have hb : (j:ℝ) = 0 := by linarith [Nat.cast_nonneg i (α := ℝ),Nat.cast_nonneg j (α := ℝ)]
    exact ⟨by exact_mod_cast ha.trans hb.symm,.inl (by exact_mod_cast ha)⟩
  have ha : (i:ℝ)+1 = n := by linarith
  have hb : (i:ℝ) = j := by linarith
  exact ⟨by exact_mod_cast hb,.inr (by exact_mod_cast ha)⟩

theorem frame_segment (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n) :
    frame n e ↔ ∀ t ∈ Set.Icc (0:ℝ) 1, RouteBond.segment e.1 e.2 t ∈ solid n none := by
  constructor
  · intro h t _
    simp only [solid,Set.mem_setOf_eq,RouteBond.segment]
    rcases h with ⟨he,h⟩|⟨he,h⟩
    · rw [← he,fixed_coord]
      rcases h with h|h
      · exact .inl (by simp [h])
      · have h' : (e.1.1:ℝ)+1 = n := by exact_mod_cast h
        exact .inr (.inr (.inl (by linarith)))
    · rw [← he,fixed_coord]
      rcases h with h|h
      · exact .inr (.inl (by simp [h]))
      · have h' : (e.1.2:ℝ)+1 = n := by exact_mod_cast h
        exact .inr (.inr (.inr (by linarith)))
  intro h
  obtain ⟨hx₁,hy₁⟩ := grid_mem.mp hx
  obtain ⟨hx',hy'⟩ := grid_mem.mp hy
  rcases h (1/2) (by norm_num) with h|h|h|h
  · exact .inl (exterior_coord hx₁ hx' (.inl h))
  · exact .inr (exterior_coord hy₁ hy' (.inl h))
  · exact .inl (exterior_coord hx₁ hx' (.inr h))
  · exact .inr (exterior_coord hy₁ hy' (.inr h))

theorem segment_on_grid (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n)
    (ha : augmented V e.1 e.2) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    OnGrid n V (RouteBond.segment e.1 e.2 t) := by
  rcases ht.1.eq_or_lt with he|h
  · exact .inl ⟨e.1,hx,he ▸ (segment_ends e.1 e.2).1.symm⟩
  rcases ht.2.eq_or_lt with he|h'
  · exact .inl ⟨e.2,hy,he.symm ▸ (segment_ends e.1 e.2).2.symm⟩
  exact .inr ⟨e.1,hx,e.2,hy,ha,t,h,h',rfl⟩

theorem segment_boundary (hv : V ⊆ grid n) (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n)
    (ha : augmented V e.1 e.2) (hf : valid n V f) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, RouteBond.segment e.1 e.2 t ∈ frontier (region n f)) ↔
    (∀ t ∈ Set.Icc (0:ℝ) 1, RouteBond.segment e.1 e.2 t ∈ solid n f) := by
  rw [frontier,closure_region hf,(region_open n f).interior_eq]
  exact ⟨fun h t ht => (h t ht).1,fun h t ht => ⟨h t ht,
    fun hm => region_clear hv hf hm (segment_on_grid hx hy ha ht)⟩⟩

theorem edge_frontier_iff (hv : V ⊆ grid n) (hx : e.1 ∈ grid n) (hy : e.2 ∈ grid n)
    (ha : augmented V e.1 e.2) (f : Face) :
    Inc (allEnds n V) e f ↔ valid n V f ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, RouteBond.segment e.1 e.2 t ∈ frontier (region n f) := by
  obtain _|⟨p,tag⟩ := f
  · rw [exterior_inc hx hy ha,frame_segment hx hy,
      segment_boundary hv hx hy ha (show valid n V none by trivial)]
    exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  rw [bounded_inc hv hx hy ha p tag]
  refine and_congr_right fun hf => ?_
  rw [segment_boundary hv hx hy ha hf,← solid_vertex hf,← solid_vertex hf]
  constructor
  · exact fun h t ht => solid_line h.1 h.2 ⟨t,ht⟩
  intro h
  exact ⟨(segment_ends e.1 e.2).1 ▸ h 0 (by norm_num),
    (segment_ends e.1 e.2).2 ▸ h 1 (by norm_num)⟩

end
end Paper.RouteDual
