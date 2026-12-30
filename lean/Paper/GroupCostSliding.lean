import Paper.GroupCostReveal
import Paper.SlidingCost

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

variable {L N D d w : ℕ} {σ : ℕ → Fin 4} {G : Partition L N D}

/-- Charge a reveal to the physical row separation and the number of
complete rows lying outside the extended window. -/
theorem sliding_reveal (hp : PairEstimate σ G d)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L)
    (T S : Finset (Site L)) (i j : ↥S)
    (hS : S ⊆ insert i.val (extendedWindow T G w i.val))
    (hj : j.val ∈ extendedWindow T G w i.val \ retainedWindow T w i.val) :
    pairMean (ShellCut.flipMeasure σ L d S)
      (fun u => ShellCut.marginal σ L d S u.1) Prod.snd i j ≤
      144 * exp 1 * ((N : ℝ)^2 * exp (-((w : ℝ) / D - 1)) +
        exp (-((L : ℝ) / (2 * D)))) := by
  have hk := (grid_mem.mp (blockOf_in_grid G i.val)).1
  obtain ⟨A, hcard, hgrid, hun, hdist⟩ := outside_witnesses G hk
    (S := S) (w := w) (fun x hx => extendedWindow_strip G T w i.val x (hS hx))
  obtain ⟨hspan, hR⟩ := row_dist_to_block_dist G (x := i.val) (y := j.val)
    (extendedWindow_gap hj)
  have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D from G.positive)
  have hM : (L : ℝ) / (2 * D) ≤ A.card := by
    rw [div_le_iff₀ (by positivity), mul_comm, hcard]
    exact_mod_cast complete_rows_lower G hk hw hbig
  refine (hp S i j _ hspan A hgrid (fun a ha => hun ⟨a, ha⟩) _
    (Or.inl rfl) hdist).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hR)) (sq_nonneg _))
    (exp_le_exp.mpr (neg_le_neg hM))

/-- Aggregate the reveal bound for a fixed mask before taking expectations. -/
theorem fixed_mask (hp : PairEstimate σ G d)
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (T : Finset (Site L)) (i : Site L) :
    meanResidual σ L d (retainedWindow T w i)
        (extendedWindow T G w i \ retainedWindow T w i) i ≤
      sites L * (144 * exp 1 * ((N : ℝ)^2 * exp (-((w : ℝ) / D - 1)) +
        exp (-((L : ℝ) / (2 * D))))) := by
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
  apply sliding_reveal hp hw hbig T S a b
  · rw [ha]
    exact hS.trans (insert_subset_insert i hsub)
  · rw [ha]
    exact hb

/-- Absorb the summation over all sites using the window hypothesis. -/
theorem absorb (G : Partition L N D) {lam : ℝ} (hw : 4*w ≤ L)
    (hlam : lam ≤ rate D) (hwin : sites L * exp (-lam/2*w) ≤ 1) :
    sites L * (144 * exp 1 * ((N : ℝ)^2 * exp (-((w : ℝ) / D - 1)) +
      exp (-((L : ℝ) / (2 * D))))) ≤
    (144 * exp 1 * (exp 1 + 1)) * (sites L * exp (-lam*w)) := by
  unfold rate at hlam
  have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D from G.positive)
  have hN : (N : ℝ)^2 ≤ sites L := by
    rw [sites, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (grid_bounds G).1) 2
  have hdist := SlidingCost.distance_bound hD (Nat.cast_nonneg w) hlam hN hwin
  have hrow : exp (-((L : ℝ)/(2*D))) ≤ exp (-lam*w) := by
    rw [exp_le_exp, neg_mul]
    apply neg_le_neg
    refine (mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg w)).trans ?_
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show w ≤ L by omega)) (by positivity)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hdist hrow)
    (by positivity : (0 : ℝ) ≤ 144 * exp 1)) (Nat.cast_nonneg _)).trans_eq (by ring)

/-- The full sliding contribution in the grouped band closure. -/
theorem cost_le (hp : PairEstimate σ G d) {γ lam : ℝ}
    (hw : 4*w ≤ L) (hbig : 12*D ≤ L) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hlam : lam ≤ rate D) (hwin : sites L * exp (-lam/2*w) ≤ 1) (i : Site L) :
    cost σ G d w γ i ≤ (144 * exp 1 * (exp 1 + 1)) * (sites L * exp (-lam*w)) := by
  let A := 144 * exp 1 * (exp 1 + 1)
  have hm : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← powerset_univ]
    exact mask_normalized γ
  have hbound (T : Finset (Site L)) := (fixed_mask hp hw hbig T i).trans
    (absorb G hw hlam hwin)
  calc
    _ ≤ ∑ S : Finset (Site L), maskWeight γ S * (A * (sites L * exp (-lam*w))) := by
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (pow_nonneg hg _) (pow_nonneg (sub_nonneg.mpr hg') _))
      split
      · exact hbound _
      · unfold A sites
        positivity
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

end
end Paper.GroupCost
