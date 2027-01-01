import Paper.RouteRevealWhole

/-!
# Physical-row part of the grouped comparison

SM S4, lines 1674–1680. The same physical shell bound applies to the
difference of the two windows. The complete exterior rows are all
permanent in this order, so the unread term keeps β rather than β/3.
-/
set_option autoImplicit false
namespace Paper.RouteReveal
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.CycleCircuit Paper.GroupOrder Paper.GroupCost Paper.BandClosure
open Paper.WholeCost (radius)
open Paper.Sampler (retainedWindow not_mem_pastOf windowOf_subset_pastOf)
noncomputable section

variable {L N D d w : ℕ} {σ : ℕ → Fin 4} {β γ : ℝ} {G : Partition L N D}

/-- All M rows are available even at the last physical-row reveal. -/
theorem row_unread (G : Partition L N D) (T : Finset (Site L)) (i : Site L)
    {S : Finset (Site L)} (hS : S ⊆ insert i (extendedWindow T G w i)) :
    (outsideRows G w (blockOf G i).1).card ≤ unreadCount G S := by
  obtain ⟨A,hc,ha⟩ := reserve_holes (extendedWindow_strip G T w i)
    (R := outsideRows G w (blockOf G i).1) Subset.rfl (Y := ∅) (disjoint_empty_right _)
  rw [union_empty] at ha
  rw [← hc]
  exact (projection_le (ha.mono hS)).trans (le_max_left _ _)

/-- The two distinct costs for a fixed mask, before absorbing the second. -/
theorem sliding_terms (hp : SharpPairEstimate σ G d β) (hb : 0 ≤ β)
    (T : Finset (Site L)) (i : Site L) (w : ℕ) :
    let M := (outsideRows G w (blockOf G i).1).card
    meanResidual σ L d (retainedWindow T w i)
      (extendedWindow T G w i \ retainedWindow T w i) i ≤
      distanceCoefficient D * (sites L * exp (-rate D*w)) +
      144*exp 1 * (sites L * exp (-β * (M:ℝ))) := by
  intro M
  let B := retainedWindow T w i
  let C := extendedWindow T G w i \ B
  have hgap (j : Site L) (hj : j ∈ C) : w < radius i j :=
    lt_of_lt_of_le (extendedWindow_gap hj) (le_max_left _ _)
  have hBC : Disjoint B C := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hiB : i ∉ B := fun h => not_mem_pastOf i (windowOf_subset_pastOf w i (mem_inter.mp h).2)
  have hiC : i ∉ C := fun h =>
    not_mem_pastOf i (mem_inter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).2
  let U := fun j => 144*exp 1 * ((N:ℝ)^2 * exp (-(separation G i j:ℝ)) + exp (-β * (M:ℝ)))
  refine (meanResidual_le_sum (U := U) hBC hiB hiC ?_).trans ?_
  · intro S a b ha _ hS
    have hsub : B ∪ C ⊆ extendedWindow T G w i :=
      union_subset (retainedWindow_subset G T w i) (fun _ h => (mem_sdiff.mp h).1)
    have hn : M ≤ unreadCount G S := row_unread G T i (hS.trans (insert_subset_insert i hsub))
    refine (pair hp S a b).trans ?_
    rw [ha]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hn) (neg_nonpos.mpr hb))))
      (by positivity)
  · unfold U
    rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,mul_add]
    exact add_le_add (distance_sum G hgap) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (card_le_sites C) (exp_pos _).le) (by positivity))

/-- Every mask satisfies the window bound, with no logarithmic lower
cutoff on the width. -/
theorem sliding (hp : SharpPairEstimate σ G d β) (hb : 1 ≤ β)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (T : Finset (Site L)) (i : Site L) :
    meanResidual σ L d (retainedWindow T w i)
      (extendedWindow T G w i \ retainedWindow T w i) i ≤
      (distanceCoefficient D + 144*exp 1) * (sites L * exp (-rate D*w)) := by
  let M := (outsideRows G w (blockOf G i).1).card
  have hk := (grid_mem.mp (blockOf_in_grid G i)).1
  have hm : w ≤ 2*D*M := (show w ≤ L by omega).trans (complete_rows_lower G hk hw hbig)
  have hD : (0:ℝ) < D := by exact_mod_cast G.positive
  have hr : rate D * w ≤ β * M := by
    refine le_trans ?_ (le_mul_of_one_le_left (Nat.cast_nonneg _) hb)
    rw [rate,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hm
  have he : exp (-β * (M:ℝ)) ≤ exp (-rate D*w) := by
    rw [exp_le_exp,neg_mul,neg_mul]
    exact neg_le_neg hr
  rw [add_mul]
  exact (sliding_terms hp (zero_le_one.trans hb) T i w).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) (by positivity)))

theorem sliding_mean (hp : SharpPairEstimate σ G d β) (hb : 1 ≤ β)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (i : Site L) :
    cost σ G d w γ i ≤ (distanceCoefficient D + 144*exp 1) *
      (sites L * exp (-rate D*w)) := by
  have hm : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← powerset_univ]
    exact mask_normalized γ
  let A := distanceCoefficient D + 144*exp 1
  calc
    _ ≤ ∑ S : Finset (Site L), maskWeight γ S * (A * (sites L * exp (-rate D*w))) := by
      refine sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _))
      split
      · exact sliding hp hb hw hbig _ i
      · unfold A sites distanceCoefficient
        positivity
    _ = _ := by rw [← Finset.sum_mul,hm,one_mul]

end
end Paper.RouteReveal
