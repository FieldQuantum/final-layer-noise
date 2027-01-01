import Paper.WholeCostDirect

/-!
# Methods, sliding the physical row window

The shell estimate controls every width, even before entering the regime
where the product of the site count and the exponential is at most one.
-/

set_option autoImplicit false
namespace Paper.Methods

open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.SingleSiteConcrete Paper.SlidingCost Paper.Sampler
open Paper.WholeCost

noncomputable section

variable {L d w : ℕ}

theorem row_unread (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (i : Site L) {S : Finset (Site L)}
    (hS : S ⊆ insert i (extendedWindow T d w i)) :
    (outsideRows L d w (blockOf L d i).1).card ≤ unreadCount d S := by
  obtain ⟨A,hc,ha⟩ := reserve_holes hd hN (extendedWindow_strip hd hN T w i)
    (R := outsideRows L d w (blockOf L d i).1) (Subset.rfl) (Y := ∅) (disjoint_empty_right _)
  rw [union_empty] at ha
  rw [← hc]
  exact (ha.mono hS).le_projection.trans (le_max_left _ _)

theorem row_reveals (hd : 1 ≤ d) (hp : UnreadPair d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (i : Site L) (w : ℕ) :
    let B := retainedWindow T w i
    let C := extendedWindow T d w i \ B
    let M := (outsideRows L d w (blockOf L d i).1).card
    meanResidual L d B C i ≤ 16 * exp 1 *
      ((N_of_Ld L d : ℝ)^2 * (∑ j ∈ C, exp (-(blockRadius d i j : ℝ))) +
        C.card * exp (-(M : ℝ))) := by
  intro B C M
  have hB := retainedWindow_subset hd hN T w i
  have hBC : Disjoint B C := disjoint_left.mpr fun _ hb hc => (mem_sdiff.mp hc).2 hb
  have hiB : i ∉ B := fun h => not_mem_pastOf i (windowOf_subset_pastOf w i (mem_inter.mp h).2)
  have hiC : i ∉ C := fun h =>
    not_mem_pastOf i (mem_inter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).2
  let U := fun j => 16 * exp 1 * ((N_of_Ld L d : ℝ)^2 *
    exp (-(blockRadius d i j : ℝ)) + exp (-(M : ℝ)))
  refine (meanResidual_le_sum (d := d) (U := U) hBC hiB hiC ?_).trans_eq ?_
  · intro S a b ha _ hS
    have hsub : B ∪ C ⊆ extendedWindow T d w i :=
      union_subset hB (fun _ h => (mem_sdiff.mp h).1)
    have hn : M ≤ unreadCount d S :=
      row_unread hd hN T i (hS.trans (insert_subset_insert i hsub))
    apply (hp L hN S a b).trans
    rw [ha]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hn)))) (by positivity)
  · unfold U
    rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]

/-- The number of complete exterior rows beats twice the physical width
divided by the largest block side. -/
theorem exterior_width {k : ℕ} (hd : 1 ≤ d) (hk : k < N_of_Ld L d)
    (hw : 4 * w ≤ L) (hbig : 12 * side d ≤ L) :
    2 * w ≤ side d * (outsideRows L d w k).card := by
  have h := complete_rows_lower hd hk hw hbig
  rw [Nat.mul_assoc] at h
  omega

theorem direct_sliding_at (hd : 1 ≤ d) (hp : UnreadPair d)
    (hw : 4 * w ≤ L) (hbig : 12 * side d ≤ L) (T : Finset (Site L)) (i : Site L) :
    meanResidual L d (retainedWindow T w i)
      (extendedWindow T d w i \ retainedWindow T w i) i ≤
      (distanceCoefficient d + 16 * exp 1) * (sites L * exp (-WholeCost.rate d*w)) := by
  let C := extendedWindow T d w i \ retainedWindow T w i
  let M := (outsideRows L d w (blockOf L d i).1).card
  have hN := grid_nonempty hd hbig
  have hk := (grid_mem.mp (blockOf_in_grid hd hN i)).1
  have hgap (j : Site L) (hj : j ∈ C) : w < radius i j :=
    lt_of_lt_of_le (extendedWindow_gap hj) (le_max_left _ _)
  have hcard : (C.card : ℝ) ≤ sites L := by
    have hs : C.card ≤ L^2 := by simpa [Site, sq] using card_le_univ C
    exact_mod_cast hs
  have hsize : (N_of_Ld L d : ℝ)^2 ≤ sites L := by
    rw [sites, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show N_of_Ld L d ≤ L from Nat.div_le_self _ _)) 2
  have hexp : exp (-(M : ℝ)) ≤ exp (-WholeCost.rate d*w) := by
    have hside : 0 < (side d : ℝ) := by exact_mod_cast side_pos hd
    rw [exp_le_exp, neg_mul]
    apply neg_le_neg
    rw [WholeCost.rate, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have hm : 2 * w ≤ side d * M := exterior_width hd hk hw hbig
    have hm' : 2 * (w : ℝ) ≤ side d * (M : ℝ) := by exact_mod_cast hm
    nlinarith
  have hs := distance_tail hd hN i C hgap
  refine (row_reveals hd hp hN T i w).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hsize hs (sum_nonneg fun _ _ => (exp_pos _).le) (by unfold sites; positivity))
    (mul_le_mul hcard hexp (exp_pos _).le (by unfold sites; positivity))) (by positivity)).trans_eq ?_
  unfold distanceCoefficient
  ring

/-- The row comparison has only a distance term for all masks and all
widths up to one fourth of the physical lattice size. -/
theorem direct_sliding :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ L w : ℕ, 4*w ≤ L → 12*side d ≤ L →
      ∀ (T : Finset (Site L)) (i : Site L),
      meanResidual L d (retainedWindow T w i)
        (extendedWindow T d w i \ retainedWindow T w i) i ≤
        (distanceCoefficient d + 16 * exp 1) * (sites L * exp (-WholeCost.rate d*w)) := by
  obtain ⟨d₀, hd₀, hp⟩ := unread_pair
  exact ⟨d₀, hd₀, fun d hd _ _ => direct_sliding_at (by omega) (hp d hd)⟩

theorem direct_sliding_mean :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ (L w : ℕ) (γ : ℝ),
    4*w ≤ L → 12*side d ≤ L → 0 ≤ γ → γ ≤ 1 → ∀ i : Site L,
    cost L d w γ i ≤
      (distanceCoefficient d + 16 * exp 1) * (sites L * exp (-WholeCost.rate d*w)) := by
  obtain ⟨d₀, hd₀, hfix⟩ := direct_sliding
  refine ⟨d₀, hd₀, ?_⟩
  intro d hd L w γ hw hbig hg hg' i
  let A := distanceCoefficient d + 16 * exp 1
  have hm : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← powerset_univ]
    exact mask_normalized γ
  calc
    _ ≤ ∑ S : Finset (Site L),
        maskWeight γ S * (A * (sites L * exp (-WholeCost.rate d*w))) := by
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (pow_nonneg hg _) (pow_nonneg (sub_nonneg.mpr hg') _))
      split
      · exact hfix d hd L w hw hbig _ i
      · unfold A sites distanceCoefficient
        positivity
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

end
end Paper.Methods
