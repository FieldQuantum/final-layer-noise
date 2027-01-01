import Paper.ContourWalkArea

/-!
# Exact integer thresholds on the full short-walk domain

A single rational comparison suffices for every integer temperature
code. The upper rational 160117/231 for 1000 log 2 is so close to the
lower enclosure that multiplying by any area up to 740 cannot insert
a second integer between them. The geometric bounds give area at most
676 for loops and at most 392 for arcs in the finite computation.
-/
set_option autoImplicit false

namespace Paper.ContourWalk
open DepthCount DepthCount.Walk DepthCount.Walk.Dir

variable {c k : ℕ} {A : ℤ}

theorem cut_exact_area (hA : A ≤ 740) :
    (Kernel.cut c k : ℤ) < A ↔ (c:ℝ)/1000 * k < (A:ℝ) * Real.log 2 := by
  refine ⟨?_,cut_lt⟩
  intro h
  have hp : 0 < A := by omega
  have hn := (Nat.div_lt_iff_lt_mul (show 0 < 693147181 by decide)).mp
    (show c*k*1000000/693147181 < A.toNat by unfold Kernel.cut at h; omega)
  have hu : (c*k)*231 < A.toNat*160117 := by omega
  have hl : (c*k)*10000000 < A.toNat*6931471803 := by omega
  have hr : (c : ℝ)*k*10000000 < (A.toNat : ℝ)*6931471803 := by exact_mod_cast hl
  rw [show (A.toNat : ℝ) = (A : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hp.le)] at hr
  have hb := mul_lt_mul_of_pos_left Real.log_two_gt_d9 (Int.cast_pos.mpr hp)
  linarith only [hr,hb]

theorem short_loop_exact (hk : k ≤ 104) (w : Path) :
    w ∈ loopSet c k ↔ w ∈ paths Kernel.horizontal k ∧ x w = 0 ∧ y w = 0 ∧
      (c:ℝ)/1000 * k < (area w:ℝ) * Real.log 2 := by
  rw [mem_loopSet]
  refine and_congr_right fun hw => and_congr_right fun hx => and_congr_right fun hy => ?_
  have h₁ := loop_area hx hy
  rw [length_path hw] at h₁
  have h₂ : (k : ℤ)^2 ≤ 104^2 := by gcongr; omega
  exact cut_exact_area (by norm_num at h₂; omega)

theorem short_arc_exact (P : Mode) (hk : k ≤ 56) (w : Path) :
    w ∈ arcSet P c k ↔ w ∈ paths P k ∧ y w = 0 ∧ normalLast w = true ∧
      (c:ℝ)/1000 * k < (area w:ℝ) * Real.log 2 := by
  rw [mem_arcSet]
  refine and_congr_right fun hw => and_congr_right fun hy => and_congr_right fun _ => ?_
  have h₁ := arc_area hy
  rw [length_path hw] at h₁
  have h₂ : (k : ℤ)^2 ≤ 56^2 := by gcongr; omega
  exact cut_exact_area (by norm_num at h₂; omega)

/-- Checking one word only visits its own prefixes. -/
def accepts (P : Mode) : Path → Bool
  | [] => true
  | d :: w => accepts P w && available P w d && decide (w.head? ≠ some (opp d))

theorem accepts_iff (P : Mode) (w : Path) : accepts P w = true ↔ w ∈ paths P w.length := by
  induction w with
  | nil => simp [accepts,paths]
  | cons d w ih => simp [accepts,mem_paths,ih,and_assoc]

/-- A six by five loop and an arc along three sides of a five by three
rectangle. The words store the most recent step first. -/
def loop22 : Path := [south,south,south,south,south,west,west,west,west,west,west,
  north,north,north,north,north,east,east,east,east,east,east]

def arc11 : Path := [south,south,south,west,west,west,west,west,north,north,north]

theorem loop22_mem : loop22 ∈ loopSet 867 22 := by
  rw [mem_loopSet]
  exact ⟨(accepts_iff Kernel.horizontal loop22).mp (by decide),by decide⟩

theorem arc11_mem : arc11 ∈ arcSet ⟨true,true⟩ 867 11 := by
  rw [mem_arcSet]
  exact ⟨(accepts_iff ⟨true,true⟩ arc11).mp (by decide),by decide⟩

theorem cut_exact_product (hk : c*k ≤ 512000) :
    (Kernel.cut c k : ℤ) < A ↔ (c:ℝ)/1000 * k < (A:ℝ) * Real.log 2 := by
  by_cases hA : A ≤ 740
  · exact cut_exact_area hA
  have hu : (c : ℝ) * k ≤ 512000 := by exact_mod_cast hk
  have hl : 740 < (A : ℝ) := by exact_mod_cast (lt_of_not_ge hA)
  have hb := mul_lt_mul_of_pos_left Real.log_two_gt_d9 (show 0 < (A:ℝ) by linarith)
  exact ⟨fun _ => by linarith only [hu,hl,hb],cut_lt⟩

theorem loop_zero (hc : 867 ≤ c) (hk : k < 22) : loopCount c k = 0 := by
  by_contra! hp
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp)
  obtain ⟨ht,hx,hy,hs⟩ := (short_loop_exact (by omega : k ≤ 104) w).mp hw
  rw [← length_path ht] at hs hk
  exact (not_lt_of_ge (loop_length hc hx hy hs)) hk

theorem arc_zero (hc : 867 ≤ c) (hk : k < 11) (P : Mode) : arcCount P c k = 0 := by
  by_contra! hp
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp)
  obtain ⟨ht,hy,_,hs⟩ := (short_arc_exact P (by omega : k ≤ 56) w).mp hw
  rw [← length_path ht] at hs hk
  exact (not_lt_of_ge (arc_length hc hy hs)) hk

/-- Both length cutoffs are attained by words passing the strict test
at the smallest temperature parameter of the schedule. -/
theorem sharp_cutoffs :
    (∀ c ≥ 867, ∀ k < 22, loopCount c k = 0) ∧ 0 < loopCount 867 22 ∧
    (∀ c ≥ 867, ∀ k < 11, maxArcCount c k = 0) ∧ 0 < maxArcCount 867 11 := by
  refine ⟨fun _ hc _ hk => loop_zero hc hk,Finset.card_pos.mpr ⟨_,loop22_mem⟩,?_,?_⟩
  · intro c hc k hk
    simp [maxArcCount,arc_zero hc hk]
  · exact (Finset.card_pos.mpr ⟨_,arc11_mem⟩).trans_le (arc_le_max ⟨true,true⟩ _ _)

end Paper.ContourWalk
