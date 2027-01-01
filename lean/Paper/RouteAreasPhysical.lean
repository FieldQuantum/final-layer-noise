import Paper.RouteAreasSupport

/-!
# Physical support on a slice with no holes

An edge of the closing face separates an active cell from a missing
cell. Two missing neighbours can therefore cross neither the path nor
its closure. A missing cell admits a ray of missing cells to the
exterior, so its winding is zero. This identifies the integer winding
support exactly with the physical sites flipped by contour deletion.
-/

set_option autoImplicit false

namespace Paper.RouteAreas
open ContourSplit ContourSplit.Winding ContourShape Finset
open FinalLayer (Point)
open DepthGeometry (Box Incidence active)

variable {W : Finset Point} {C : Finset Edge} {l : List Vertex} {u v p : Vertex}
  {b : Bool} {z t n : ℤ} {V : Box} {I : Finset Incidence} {a : Bool → ℕ}

/-- Exactly one incident cell is occupied at each edge of the closing segment. -/
def boundaryClose (W : Finset Point) (u v : Vertex) : Prop :=
  (u.2 = v.2 ∧ ∀ s, min u.1 v.1 ≤ s → s < max u.1 v.1 →
    (cell W (s,u.2) ↔ ¬cell W (s,u.2-1))) ∨
  (u.1 = v.1 ∧ ∀ s, min u.2 v.2 ≤ s → s < max u.2 v.2 →
    (cell W (u.1,s) ↔ ¬cell W (u.1-1,s)))

theorem boundaryClose.symm (h : boundaryClose W u v) : boundaryClose W v u := by
  rcases h with ⟨he,hc⟩|⟨he,hc⟩
  · exact .inl ⟨he.symm,by rw [min_comm,max_comm,← he]; exact hc⟩
  · exact .inr ⟨he.symm,by rw [min_comm,max_comm,← he]; exact hc⟩

theorem boundaryClose.straight (h : boundaryClose W u v) : straight W u v := by
  rcases h with ⟨he,hc⟩|⟨he,hc⟩
  · refine .inl ⟨he,fun i hi hi' hint => ?_⟩
    obtain ⟨h₁,h₂⟩ := mem_horizontal.mp hint
    exact (hc i hi hi').mp h₁ h₂
  · refine .inr ⟨he,fun i hi hi' hint => ?_⟩
    obtain ⟨h₁,h₂⟩ := mem_vertical.mp hint
    exact (hc i hi hi').mp h₁ h₂

theorem loop_boundary (hl : Loop W C l) : boundaryClose W (start l) (finish l) := by
  rw [hl.closed]
  exact .inl ⟨rfl,fun _ _ _ => by omega⟩

theorem plane_boundary {k : ℕ} (hp : Plane W b z t k) (hn : Near k (line b z t) v)
    (hv : axis b v = z) : boundaryClose W (line b z t) v := by
  have ht := hn.coord (!b)
  rw [axis_other] at ht
  obtain ⟨e,he⟩ := hp
  have hh (s : ℤ) (hs : min t (axis (!b) v) ≤ s) (hs' : s < max t (axis (!b) v)) :
      cell W (line b z s) ↔ ¬cell W (line b (z-1) s) := by
    have h : BoxNear k t s := by unfold BoxNear; omega
    rw [he _ _ (by unfold BoxNear; omega) h,he _ _ (by unfold BoxNear; omega) h]
    split_ifs <;> omega
  cases b
  · exact Or.inl ⟨hv.symm,hh⟩
  · exact Or.inr ⟨hv.symm,hh⟩

theorem arc_boundary (ha : Arc W C l) (ho : Flat W C.card (start l) ∨ Flat W C.card (finish l)) :
    boundaryClose W (start l) (finish l) := by
  have he := endpoints (trace_nonempty ha.toTrace)
  have hn := trace_near ha.toTrace he.1 he.2
  rcases ho with ⟨b,z,t,hu,hp⟩|⟨b,z,t,hu,hp⟩
  · have hv := (plane_side ha hp (hu ▸ he.1)).2.1
    rw [hu] at hn ⊢
    exact plane_boundary hp hn hv
  · have hv := (plane_side ha hp (hu ▸ he.2)).1
    rw [hu] at hn ⊢
    exact (plane_boundary hp hn.symm hv).symm

private theorem absent_mark (hc : boundaryClose W (start l) (finish l)) {i j : ℤ}
    (hx : ¬ cell W (i,j)) (hy : ¬ cell W (i,j-1)) :
    (mark (finish l).1 i - mark (start l).1 i) * hit (start l).2 j = 0 := by
  rcases hc with ⟨_,hc⟩|⟨he,_⟩
  · by_cases h : (start l).2 = j
    · subst j
      have hh : mark (start l).1 i = mark (finish l).1 i :=
        mark_agree (fun ⟨ha,hb⟩ => hx ((hc i ha hb).mpr hy))
      rw [hh,sub_self,zero_mul]
    · simp [hit,h]
  · rw [he,sub_self,zero_mul]

private theorem absent_mark' (hc : boundaryClose W (start l) (finish l)) {i j : ℤ}
    (hx : ¬ cell W (i,j)) (hy : ¬ cell W (i-1,j)) :
    hit (finish l).1 i * (mark (finish l).2 j - mark (start l).2 j) = 0 := by
  rcases hc with ⟨he,_⟩|⟨he,hc⟩
  · rw [he,sub_self,mul_zero]
  · by_cases h : (finish l).1 = i
    · rw [← he] at h
      subst i
      have hh : mark (start l).2 j = mark (finish l).2 j :=
        mark_agree (fun ⟨ha,hb⟩ => hx ((hc j ha hb).mpr hy))
      rw [hh,sub_self,mul_zero]
    · simp [hit,h]

def indexAt (l : List Vertex) (p : Vertex) := wind l p.1 p.2

theorem missing_step (ht : Trace C l) (hi : C ⊆ internal W)
    (hc : boundaryClose W (start l) (finish l))
    (hx : ¬ cell W (line b z t)) (hy : ¬ cell W (line b (z-1) t)) :
    indexAt l (line b z t) = indexAt l (line b (z-1) t) := by
  cases b
  · have hh : horizontal t z ∉ C := fun h => hx (mem_horizontal.mp (hi h)).1
    have hz := ((horizontal_size ht t z).resolve_right (fun h => hh h.1)).2
    change wind l t z = wind l t (z-1)
    rw [← sub_eq_zero,horizontal_difference ht.chain,hz,absent_mark hc hx hy,add_zero]
  · have hh : vertical z t ∉ C := fun h => hx (mem_vertical.mp (hi h)).1
    have hz := ((vertical_size ht z t).resolve_right (fun h => hh h.1)).2
    change wind l z t = wind l (z-1) t
    symm
    rw [← sub_eq_zero,vertical_difference ht.chain,hz,absent_mark' hc hx hy,add_zero]

theorem active_of_wind (ht : Trace C l) (hi : C ⊆ internal (active V I a))
    (hc : boundaryClose (active V I a) (start l) (finish l))
    (hw : wind l p.1 p.2 ≠ 0) : cell (active V I a) p := by
  by_contra h
  obtain ⟨b,hr⟩ := no_holes h
  obtain ⟨n,hn⟩ := box_exists l
  let f (r : ℤ) := indexAt l (line b r (axis (!b) p))
  have h₀ : f (axis b p) ≠ 0 := by simpa only [f,line_axis] using (show indexAt l p ≠ 0 from hw)
  have hb (r : ℤ) (hf : f r ≠ 0) : -n ≤ r ∧ r ≤ n := by
    have hm : line b r (axis (!b) p) ∈ region l n := (mem_region hn).mpr hf
    have hm' := (mem_filter.mp hm).1
    cases b
    · exact mem_Icc.mp (mem_product.mp hm').2
    · exact mem_Icc.mp (mem_product.mp hm').1
  rcases hr with hr|hr
  · have he (k : ℕ) : f (axis b p - k) ≠ 0 := by
      induction k with
      | zero => simpa only [Nat.cast_zero,sub_zero]
      | succ k ih =>
        have hh := hr (k+1)
        rw [Nat.cast_add,Nat.cast_one,← sub_sub] at hh ⊢
        exact (missing_step ht hi hc (hr k) hh).symm.trans_ne ih
    have := hb _ (he (axis b p + n + 1).toNat)
    omega
  · have he (k : ℕ) : f (axis b p + k) ≠ 0 := by
      induction k with
      | zero => simpa only [Nat.cast_zero,add_zero]
      | succ k ih =>
        have hh := hr (k+1)
        rw [Nat.cast_add,Nat.cast_one,← add_assoc] at hh ⊢
        have hs := missing_step ht hi hc hh (by rw [add_sub_cancel_right]; exact hr k)
        rw [add_sub_cancel_right] at hs
        exact hs.trans_ne ih
    have := hb _ (he (n - axis b p + 1).toNat)
    omega

theorem physical_region (ht : Trace C l) (hi : C ⊆ internal (active V I a))
    (hc : boundaryClose (active V I a) (start l) (finish l)) (hn : ∀ p ∈ l, p ∈ box n) :
    (enclosed (active V I a) l).image pos = region l n := by
  ext p
  rw [mem_region hn]
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact level_mem (P := (· ≠ 0)) hq
  · intro hw
    have hm : cell (enclosed (active V I a) l) p :=
      (cell_level (P := (· ≠ 0)) (active_of_wind ht hi hc hw)).mpr hw
    exact mem_image.mpr ⟨_,hm.2.2,by simp [pos,hm.1,hm.2.1]⟩

theorem physical_card (h : Contour (active V I a) C) (ht : Trace C l)
    (hc : boundaryClose (active V I a) (start l) (finish l)) :
    ((enclosed (active V I a) l).card : ℤ) = |area l| := by
  obtain ⟨n,hn⟩ := box_exists l
  have hi : Function.Injective pos := by
    intro x y e
    simpa [pos,Prod.ext_iff] using e
  rw [← card_image_of_injective _ hi,physical_region ht h.shared hc hn]
  exact region_area h ht hc.straight hn

end Paper.RouteAreas
