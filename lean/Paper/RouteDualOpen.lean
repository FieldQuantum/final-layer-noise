import Paper.RouteDualCover

/-!
# SM 1364. Each open region is connected and contains its dual vertex

Use straight paths in the bounded regions. The exterior is the union
of four open half-planes, each overlapping the next. This description
includes degenerate grids with zero or one vertex.
-/

set_option autoImplicit false
namespace Paper.RouteDual
open Finset FinalLayer Paper.RouteBond Paper.RouteBond.Curve unitInterval
noncomputable section

variable {n : ℕ} {V : Finset Point} {p a : Point} {z w : Plane} {f : Face}
  {t u d : ℝ} {i j : ℕ}

private theorem interior_open (p : Point) : IsOpen {z : Plane | Interior p z} :=
  ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))

theorem radius_continuous (p a : Point) : Continuous (radius p a) := by
  unfold radius offset
  split <;> split <;> fun_prop

theorem region_open (n : ℕ) (f : Face) : IsOpen (region n f) := by
  obtain _|⟨p,_|a⟩ := f
  · exact (isOpen_lt continuous_fst continuous_const).union
      ((isOpen_lt continuous_snd continuous_const).union
        ((isOpen_lt continuous_const continuous_fst).union
          (isOpen_lt continuous_const continuous_snd)))
  · exact interior_open p
  exact (interior_open p).inter (isOpen_lt (radius_continuous p a) continuous_const)

private theorem center_coord (hl : i ≤ j) (hu : j ≤ i+1) :
    let s : ℝ := (i+1/2+j)/2
    (i < s ∧ s < i+1) ∧ offset i j s = 1/4 := by
  rcases (show j = i ∨ j = i+1 by omega) with rfl|rfl <;>
    simp only [offset,Nat.succ_ne_self,if_true,if_false,Nat.cast_add,Nat.cast_one] <;>
    exact ⟨⟨by linarith,by linarith⟩,by ring⟩

theorem center_mem (hf : valid n V f) : center f ∈ region n f := by
  obtain _|⟨p,_|a⟩ := f
  · exact Or.inl (by norm_num [center])
  · simp only [region,center,Set.mem_setOf_eq,Interior]
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf.2.2.1
  obtain ⟨hx,hx'⟩ := center_coord h₁ h₂
  obtain ⟨hy,hy'⟩ := center_coord h₃ h₄
  refine ⟨⟨hx,hy⟩,?_⟩
  simp only [radius,center,hx',hy']
  norm_num

private theorem straight_connected {U : Set Plane}
    (h : ∀ z ∈ U, ∀ w ∈ U, ∀ t : I, line z w t ∈ U) : IsPreconnected U := by
  rintro A B ha hb hs ⟨z,hz,hz'⟩ ⟨w,hw,hw'⟩
  have hsub : Set.range (line z w) ⊆ U := by
    rintro _ ⟨t,rfl⟩
    exact h z hz w hw t
  obtain ⟨x,hx,hx'⟩ := isPreconnected_range (line z w).continuous A B ha hb (hsub.trans hs)
    ⟨_,⟨0,(line z w).source⟩,hz'⟩ ⟨_,⟨1,(line z w).target⟩,hw'⟩
  exact ⟨x,hsub hx,hx'⟩

private theorem blend_lt (s : I) (ht : t < d) (hu : u < d) : blend s t u < d := by
  unfold blend
  rcases s.2.2.eq_or_lt with h|h
  · rw [h,sub_self,zero_mul,zero_add,one_mul]
    exact hu
  nlinarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr ht),
    mul_nonneg s.2.1 (sub_nonneg.mpr hu.le)]

private theorem lt_blend (s : I) (ht : d < t) (hu : d < u) : d < blend s t u := by
  unfold blend
  rcases s.2.2.eq_or_lt with h|h
  · rw [h,sub_self,zero_mul,zero_add,one_mul]
    exact hu
  nlinarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr ht),
    mul_nonneg s.2.1 (sub_nonneg.mpr hu.le)]

theorem interior_line (hz : Interior p z) (hw : Interior p w) (s : I) :
    Interior p (line z w s) :=
  ⟨⟨lt_blend s hz.1.1 hw.1.1,blend_lt s hz.1.2 hw.1.2⟩,
    lt_blend s hz.2.1 hw.2.1,blend_lt s hz.2.2 hw.2.2⟩

theorem radius_line (p a : Point) (z w : Plane) (s : I) :
    radius p a (line z w s) = blend s (radius p a z) (radius p a w) := by
  simp only [radius,offset,line_apply,blend]
  split <;> split <;> ring

private theorem exterior_connected (n : ℕ) : IsPreconnected (region n none) := by
  let L : Set Plane := {z | z.1 < 0}
  let B : Set Plane := {z | z.2 < 0}
  let R : Set Plane := {z | (n:ℝ)-1 < z.1}
  let T : Set Plane := {z | (n:ℝ)-1 < z.2}
  have hL : IsPreconnected L := straight_connected (fun _ hz _ hw s => blend_lt s hz hw)
  have hB : IsPreconnected B := straight_connected (fun _ hz _ hw s => blend_lt s hz hw)
  have hR : IsPreconnected R := straight_connected (fun _ hz _ hw s => lt_blend s hz hw)
  have hT : IsPreconnected T := straight_connected (fun _ hz _ hw s => lt_blend s hz hw)
  have h₁ : (-1:ℝ) < 0 := by norm_num
  have h₂ : (n:ℝ)-1 < n := by linarith
  have hRT := hR.union ((n:ℝ),(n:ℝ)) h₂ h₂ hT
  have hBRT := hB.union ((n:ℝ),-1) h₁ (.inl h₂) hRT
  exact hL.union (-1,-1) h₁ (.inl h₁) hBRT

theorem region_preconnected (n : ℕ) (f : Face) : IsPreconnected (region n f) := by
  obtain _|⟨p,_|a⟩ := f
  · exact exterior_connected n
  · exact straight_connected (fun _ hz _ hw s => interior_line hz hw s)
  refine straight_connected fun z hz w hw s => ⟨interior_line hz.1 hw.1 s,?_⟩
  rw [radius_line]
  exact blend_lt s hz.2 hw.2

end
end Paper.RouteDual
