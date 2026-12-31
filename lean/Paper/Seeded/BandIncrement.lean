import Paper.Seeded.BandColumns

/-!
# Extending a set of revealed sites

ArXiv supplementary material, `sm:bands`, "Summing the reveals". One application
of `residual_extend` handles an arbitrary batch of sites. The unread blocks
are tested against the **final** exposed set in this batch, which includes
both endpoints of every reveal. Applying this result first to the ordinary
sites and then separately to each reserved block allows the count to vary.
The physical-distance term is bounded uniformly throughout the batch.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandIncrement

open Finset Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.CoarseGrid Paper.HaarMeasure Paper.Seeded.Sampler
open Paper.Seeded.SingleSiteConcrete Paper.Seeded.BandColumns

noncomputable section

/-- No newly revealed site means no change from the initial conditional mean. -/
theorem residual_empty (L d : ℕ) (B : Finset (Site L)) (i : Site L) :
    meanResidual L d B ∅ i = 0 := by
  have hz (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
      residualNorm (residualTable (circuitBorn L d U) B ∅ i) = 0 := by
    rw [residualNorm_eq_prediction_diff (circuitBorn_nonneg L d U)
      (by simp : Disjoint B (∅ : Finset (Site L))) i]
    simp
  unfold meanResidual
  simp_rw [hz]
  simp

/-- Pointwise in the circuit. Binary revelation works on null records as well. -/
private lemma insert_site {V : Type} [DecidableEq V] [Fintype V]
    {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {B D : Finset V} {i j : V} (hBD : Disjoint B D) (hj : j ∉ B) :
    residualNorm (residualTable p B (insert j D) i) ≤
      residualNorm (residualTable p B D i) +
      ∑ x : V → Bool, p x * |condCovOn p (B ∪ D) i j x| := by
  have hstep : (∑ x : V → Bool, p x *
      |condSpinOn p (insert j (B ∪ D)) i x - condSpinOn p (B ∪ D) i x|) ≤
      ∑ x : V → Bool, p x * |condCovOn p (B ∪ D) i j x| := by
    have hs : (B ∪ D) ∪ {j} = insert j (B ∪ D) := by
      ext x
      simp only [mem_union, mem_singleton, mem_insert]
      exact or_comm
    simpa [hs] using reveal_sequence (revelation_history hp (B ∪ D) i [j])
  rw [residualNorm_eq_prediction_diff hp (disjoint_insert_right.mpr ⟨hj, hBD⟩) i,
    residualNorm_eq_prediction_diff hp hBD i, union_insert, add_comm]
  refine le_trans ?_ (add_le_add hstep le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hp x)

variable {L d w m : ℕ} {B C A : Finset (Site L)} {i : Site L}

/-- Integrate the one-step bound against the actual product Haar measure. -/
private lemma insert_mean {j : Site L} (hBA : Disjoint B A) (hj : j ∉ B) :
    meanResidual L d B (insert j A) i ≤ meanResidual L d B A i +
      ∫ U, (∑ x : Site L → Bool, circuitBorn L d U x *
        |condCovOn (circuitBorn L d U) (B ∪ A) i j x|)
        ∂circuitHaar (Fin (circuitEdges L d).length) := by
  have ha := integrable_residualNorm (d := d) B A i
  have hc := Paper.Seeded.MainTheorems.integrable_condCovOn (d := d) (B ∪ A) i j
  unfold meanResidual
  rw [← integral_add ha hc]
  exact integral_mono (integrable_residualNorm _ _ _) (ha.add hc)
    (fun U => insert_site (circuitBorn_nonneg L d U) hBA hj)

/-- The cost of one site uniformly over all intermediate conditioning sets
in a fixed batch. Every unused block avoids the target and this site. -/
private lemma insert_cost (pair : PairBound d) (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hBC : Disjoint B C) (hi : i ∉ B ∪ C) (hOld : C ⊆ oldOf w i)
    (hm : m ≤ unreadCount (grid (N_of_Ld L d) \ (insert i (B ∪ C)).image (blockOf L d)))
    (hsub : A ⊆ C) {j : Site L} (hj : j ∈ C) (hjA : j ∉ A) :
    meanResidual L d B (insert j A) i ≤ meanResidual L d B A i +
      16 * exp 1 * ((N_of_Ld L d : ℝ)^2 * exp (1 - (w : ℝ) / (40 * (d : ℝ) * K_of_d d)) +
        exp (-(m : ℝ))) := by
  have hjB : j ∉ B := fun h => disjoint_left.mp hBC h hj
  have hij : i ≠ j := by
    intro e
    subst j
    exact hi (mem_union_right _ hj)
  have hBA : B ∪ A ⊆ B ∪ C := union_subset_union Subset.rfl hsub
  have hiBA : i ∉ B ∪ A := fun h => hi (hBA h)
  have hjBA : j ∉ B ∪ A := fun h => (mem_union.mp h).elim hjB hjA
  let P := grid (N_of_Ld L d) \ (insert i (B ∪ C)).image (blockOf L d)
  have hun : ∀ x ∈ insert i (insert j (B ∪ A)), blockOf L d x ∉ P := by
    intro x hx hblock
    apply (mem_sdiff.mp hblock).2
    apply mem_image_of_mem
    exact (insert_subset (mem_insert_self _ _) (insert_subset
      (mem_insert_of_mem (mem_union_right _ hj))
      (hBA.trans (subset_insert _ _)))) hx
  have hgap := oldOf_row_gap (hOld hj)
  have hr : w + 1 ≤ natDist i.1.1 j.1.1 := by unfold natDist; omega
  obtain ⟨hspan, hdist⟩ := row_dist_to_block_dist (x := i) (y := j) hd hN hr
  have hcov := pair L _ hN (B ∪ A) i j hij hiBA hjBA P sdiff_subset hun hspan
  apply (insert_mean (Disjoint.mono_right hsub hBC) hjB).trans
  refine add_le_add le_rfl (hcov.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [exp_le_exp, neg_one_mul]
    linarith only [hdist]
  · rw [exp_le_exp, neg_one_mul, neg_le_neg_iff]
    exact_mod_cast (show m ≤ unreadCount P from hm)

/-- Reveal any further old sites in `C ∖ A`. Only these sites pay a factor
for this batch. The initial error in `A` keeps its earlier bound. -/
theorem residual_extend (pair : PairBound d) (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {B C A : Finset (Site L)} {i : Site L}
    (hBC : Disjoint B C) (hi : i ∉ B ∪ C) (hsub : A ⊆ C) (hOld : C ⊆ oldOf w i)
    {m : ℕ} (hm : m ≤ unreadCount (grid (N_of_Ld L d) \ (insert i (B ∪ C)).image (blockOf L d))) :
    meanResidual L d B C i ≤ meanResidual L d B A i + ((C \ A).card : ℝ) *
      (16 * exp 1 * ((N_of_Ld L d : ℝ)^2 * exp (1 - (w : ℝ) / (40 * (d : ℝ) * K_of_d d)) +
        exp (-(m : ℝ)))) := by
  let cost := 16 * exp 1 * ((N_of_Ld L d : ℝ)^2 *
    exp (1 - (w : ℝ) / (40 * (d : ℝ) * K_of_d d)) + exp (-(m : ℝ)))
  have aux : ∀ T ⊆ C \ A, meanResidual L d B (A ∪ T) i ≤
      meanResidual L d B A i + (T.card : ℝ) * cost := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert j T hjT ih =>
      intro h
      obtain ⟨hj, ht⟩ := insert_subset_iff.mp h
      obtain ⟨hjC, hjA⟩ := mem_sdiff.mp hj
      have hsub' : A ∪ T ⊆ C := union_subset hsub (ht.trans sdiff_subset)
      have hj' : j ∉ A ∪ T := fun he => (mem_union.mp he).elim hjA hjT
      rw [union_insert, card_insert_of_not_mem hjT, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul, ← add_assoc]
      exact (insert_cost pair hd hN hBC hi hOld hm hsub' hjC hj').trans
        (add_le_add (ih ht) le_rfl)
  have hall := aux (C \ A) Subset.rfl
  rw [union_sdiff_of_subset hsub] at hall
  exact hall

/-- Start the revelation with no old sites yet exposed. -/
theorem residual_initial (pair : PairBound d) (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {B C : Finset (Site L)} {i : Site L}
    (hBC : Disjoint B C) (hi : i ∉ B ∪ C) (hOld : C ⊆ oldOf w i)
    {m : ℕ} (hm : m ≤ unreadCount (grid (N_of_Ld L d) \ (insert i (B ∪ C)).image (blockOf L d))) :
    meanResidual L d B C i ≤ (C.card : ℝ) *
      (16 * exp 1 * ((N_of_Ld L d : ℝ)^2 * exp (1 - (w : ℝ) / (40 * (d : ℝ) * K_of_d d)) +
        exp (-(m : ℝ)))) := by
  simpa only [residual_empty, zero_add, sdiff_empty] using
    residual_extend pair hd hN hBC hi (empty_subset _) hOld hm

end
end Paper.Seeded.BandIncrement
