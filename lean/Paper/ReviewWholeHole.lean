import Paper.ReviewWholePair

/-! # SM S3, the exact activity for the physical block estimate -/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CircuitDisintegration Paper.CoarseGrid
open Paper.CycleCircuit Paper.CycleCircuit.Exposed
open Paper.CycleCircuit.Local (threshold depth_large)
open scoped Classical
noncomputable section

variable {L d : ℕ}

theorem beta_formula (hd : threshold ≤ d) :
    beta (√(2 * q d)) = ((d:ℝ)/10000000-log 2) / 24 ∧
    2 ≤ beta (√(2 * q d)) := by
  obtain ⟨_,_,hl,_,hb⟩ := small_activity (q := q d) (exp_pos _) (q_small hd)
  refine ⟨?_,hb⟩
  have hq : 0 < q d := exp_pos _
  rw [beta,abs_of_nonpos (log_nonpos (by positivity) (by linarith)),Real.log_sqrt (by positivity),
    Real.log_mul (by norm_num) hq.ne',q,log_exp]
  ring

/-- The physical covariance and bit increment, with distance rate log 2
and hole rate equal to one twelfth of the absolute log activity. -/
theorem physical_hole (hd : threshold ≤ d) (W : Site L → Gate Qubit)
    (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (coarseCount L d))
    (hu : unread (coarseBlock L d) (insert i (insert j F)) P) (hs : separate P) :
    let R := blockGap (coarseBlock L d i) (coarseBlock L d j)
    let H := factor (q d) (coarseCount L d) R P.card
    specialCov standard L d W F i j ≤ 32 * H ∧
    specialDelta standard L d W F i j ≤ 16 * H := by
  intro R H
  have hd₁ := depth_large hd
  have hL := size_of_endpoints hij
  have hd4 : 4 ≤ d := by omega
  have hspin : specialCov standard L d W F i j ≤ 32 * H := by
    by_cases hN : 2 ≤ N_of_Ld L d
    · have hN₁ : 1 ≤ N_of_Ld L d := by omega
      rw [(specialCov_transfer standard_cyclic hL hd4 W hj i).2,
        standard_meanResidual, SlidingCost.meanResidual_singleton_eq_pairMean hij hi hj]
      let S := insert i (insert j F)
      let a : ↥S := ⟨i,mem_insert_self _ _⟩
      let b : ↥S := ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [unread_iff] at hu
      simp only [H,R,coarseBlock,if_pos hN,coarseCount,max_eq_right hN₁] at hu hp ⊢
      have hpun : ∀ x : ↥S, blockOf L d x.val ∉ P := fun x => hu x.val x.property
      have hspan := blockGap_span (blockOf L d a.val) (blockOf L d b.val)
      exact measured_pair (block := fun x : ↥S => blockOf L d x.val)
        (fun x => blockOf_in_grid (by omega) hN₁ x.val) hp hpun hs hspan
        (fun _ _ hx y hy h => mem_filter.mpr ⟨hx,y,(mem_sdiff.mp hy).1,h,(mem_sdiff.mp hy).2⟩)
        (local_moments (by omega) hN₁ S) (joint hd hN₁ a b) (exp_pos _) (q_small hd)
    · refine (specialCov_le_one standard_cyclic hL hd4 W hj i).trans ?_
      have hN₁ : N_of_Ld L d ≤ 1 := by omega
      simp only [H,R,factor,coarseCount,max_eq_left hN₁,coarseBlock,
        if_neg hN,blockGap,natDist,Nat.sub_self,Nat.add_zero,max_self,
        Nat.cast_zero,Nat.cast_one,mul_zero,exp_zero,one_pow,one_mul]
      exact one_le_mul_of_one_le_of_one_le (by norm_num)
        (le_add_of_nonneg_right (exp_pos _).le)
  exact ⟨hspin,by rw [specialCov_eq_delta] at hspin; linarith⟩

end
end Paper.ReviewWhole
