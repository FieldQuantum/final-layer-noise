import Paper.GroupCostSharpSeries

/-! Sliding the physical sampling window within one grouped band.
Uniform over the choice of retained sites. The outside rows provide
unread witnesses regardless of the random mask. -/

set_option autoImplicit false

namespace Paper.GroupCost
open Finset Real
open FinalLayer hiding rate
open Paper.Circuit Paper.CycleCircuit Paper.CoarseGrid
open Paper.GroupOrder Paper.BandClosure Paper.Sampler
noncomputable section

variable {L N D d w : ℕ} {β : ℝ} {σ : ℕ → Fin 4} {G : Partition L N D}

/-- Charge a reveal to the physical row separation and the number of
complete rows lying outside the extended window. -/
theorem SharpPairEstimate.sliding_reveal (hp : SharpPairEstimate σ G d β)
    (T S : Finset (Site L)) (i j : ↥S)
    (hS : S ⊆ insert i.val (extendedWindow T G w i.val))
    (hj : j.val ∈ extendedWindow T G w i.val \ retainedWindow T w i.val) :
    pairMean (ShellCut.flipMeasure σ L d S)
      (fun u => ShellCut.marginal σ L d S u.1) Prod.snd i j ≤
      144 * exp 1 * ((N : ℝ)^2 * exp (-((w : ℝ) / D - 1)) +
        exp (-β * (outsideRows G w (blockOf G i.val).1).card)) := by
  have hk := (grid_mem.mp (blockOf_in_grid G i.val)).1
  obtain ⟨A, hcard, hgrid, hun, hdist⟩ := outside_witnesses G hk
    (S := S) (w := w) (fun x hx => extendedWindow_strip G T w i.val x (hS hx))
  obtain ⟨hspan, hR⟩ := row_dist_to_block_dist G (x := i.val) (y := j.val)
    (extendedWindow_gap hj)
  refine (hp S i j _ hspan A hgrid (fun a ha => hun ⟨a, ha⟩) _
    (Or.inl rfl) hdist).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hR)) (sq_nonneg _))
    (by rw [hcard])

/-- Aggregate the reveal bound for a fixed mask before taking expectations. -/
theorem SharpPairEstimate.fixed_mask (hp : SharpPairEstimate σ G d β)
    (T : Finset (Site L)) (i : Site L) :
    meanResidual σ L d (retainedWindow T w i)
        (extendedWindow T G w i \ retainedWindow T w i) i ≤
      sites L * (144 * exp 1 * ((N : ℝ)^2 * exp (-((w : ℝ) / D - 1)) +
        exp (-β * (outsideRows G w (blockOf G i).1).card))) := by
  let B := retainedWindow T w i
  let C := extendedWindow T G w i \ B
  have hB := retainedWindow_subset G T w i
  have hBC : Disjoint B C := disjoint_left.mpr fun _ hb hc => (mem_sdiff.mp hc).2 hb
  have hiB : i ∉ B := fun h => not_mem_pastOf i (windowOf_subset_pastOf w i (mem_inter.mp h).2)
  have hiC : i ∉ C := fun h =>
    not_mem_pastOf i (mem_inter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).2
  have hcard : (C.card : ℝ) ≤ sites L := by
    have hle : C.card ≤ L^2 := by simpa [Site, sq] using card_le_univ C
    exact_mod_cast hle
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity))
  apply meanResidual_le_card_mul hBC hiB hiC
  intro S a b ha hb hS
  have hsub : B ∪ C ⊆ extendedWindow T G w i :=
    union_subset hB (fun _ h => (mem_sdiff.mp h).1)
  rw [← ha]
  apply hp.sliding_reveal T S a b
  · rw [ha]
    exact hS.trans (insert_subset_insert i hsub)
  · rw [ha]
    exact hb

/-- The full mask average retains the same number of complete exterior rows. -/
theorem SharpPairEstimate.cost_exact (hp : SharpPairEstimate σ G d β)
    (w : ℕ) {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1) (i : Site L) :
    cost σ G d w γ i ≤
      sites L * (144 * exp 1 * ((N : ℝ)^2 * exp (-((w : ℝ) / D - 1)) +
        exp (-β * (outsideRows G w (blockOf G i).1).card))) := by
  have hm : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← powerset_univ]
    exact mask_normalized γ
  conv_rhs =>
    rw [← one_mul (sites L * _)]
    lhs
    rw [← hm]
  rw [sum_mul]
  apply sum_le_sum
  intro S _
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (pow_nonneg hg _) (pow_nonneg (sub_nonneg.mpr hg') _))
  split
  · exact hp.fixed_mask _ _
  unfold sites
  positivity

theorem SharpPairEstimate.cost_le (hp : SharpPairEstimate σ G d β) (hb : 1 ≤ β)
    {γ lam : ℝ} (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hlam : lam ≤ rate D) (hwin : sites L * exp (-lam/2*w) ≤ 1) (i : Site L) :
    cost σ G d w γ i ≤ (144 * exp 1 * (exp 1 + 1)) * (sites L * exp (-lam*w)) := by
  refine (hp.cost_exact w hg hg' i).trans (le_trans ?_ (absorb G hw hlam hwin))
  have hk := (grid_mem.mp (blockOf_in_grid G i)).1
  have hD : (0:ℝ) < D := by exact_mod_cast (show 0 < D from G.positive)
  have hM : (L:ℝ) / (2 * D) ≤ (outsideRows G w (blockOf G i).1).card := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast complete_rows_lower G hk hw hbig
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add le_rfl (exp_le_exp.mpr ?_)
  rw [neg_mul,neg_le_neg_iff]
  exact hM.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hb)

end
end Paper.GroupCost
