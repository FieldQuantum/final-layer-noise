import Paper.SingleSiteConcrete

/-!
S4, single-site deletion with an arbitrary fixed history and earlier losses.

The three terms in the comparison have the *same* conditioning set B.  In
particular, choosing B from a fixed exterior mask requires no independence
assumption inside this deterministic statement.  The subsequent averaging
over masks must keep B fixed while varying the losses inside Y.
-/
set_option autoImplicit false
namespace Paper.BlockDeletion
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.Sampler Paper.SingleSiteConcrete
noncomputable section

variable {L d M : ℕ} {r η : ℝ} {B C Y E V : Finset (Site L)} {i : Site L}

/-- Choose a single strictly subunit rate before specifying the grid, target,
history, loss set, or representative block. -/
theorem uniform_rate (hM : 0 < M) (hr : 0 < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ k : ℕ, 0 < k → k ≤ M → η ≤ lossRate k r := by
  obtain ⟨a,ha,hu⟩ := uniform_loss_rate hM hr hr'
  refine ⟨min a (1/2), lt_min ha (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun k hk hkm => ?_⟩
  exact (min_le_left _ _).trans (hu k hk hkm)

/-- The common rate also works for any finite nonnegative mixture of the
single-block comparisons, including the mixtures in the induction on losses. -/
theorem uniform_single_data (hM : 0 < M) (hr : 0 < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ x y z, SingleData M x y z → x ≤ (1-η)*y + η/r*z := by
  obtain ⟨a,ha,ha',hu⟩ := uniform_rate hM hr hr'
  exact ⟨a,ha,ha',fun _ _ _ => single_data hr hr' ha.le hu⟩

/-- The actual spin comparison is integrable, including records of zero mass. -/
theorem integrable_spin (hBC : Disjoint B C) (i : Site L) :
    Integrable (fun U => ∑ x : Site L → Bool, circuitBorn L d U x *
      |condSpinOn (circuitBorn L d U) (B ∪ C) i x - condSpinOn (circuitBorn L d U) B i x|)
      (circuitHaar (Fin (circuitEdges L d).length)) := by
  simpa only [residualNorm_eq_prediction_diff (circuitBorn_nonneg L d _) hBC i]
    using integrable_residualNorm (d := d) B C i

/-- Haar average of the conditional-spin difference, with the Born weights. -/
theorem meanResidual_eq (hBC : Disjoint B C) (i : Site L) :
    meanResidual L d B C i =
      ∫ U, (∑ x : Site L → Bool, circuitBorn L d U x *
        |condSpinOn (circuitBorn L d U) (B ∪ C) i x - condSpinOn (circuitBorn L d U) B i x|)
        ∂circuitHaar (Fin (circuitEdges L d).length) := by
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    residualNorm_eq_prediction_diff (circuitBorn_nonneg L d U) hBC i)

/-- For every circuit, the signed table is marginalized before taking the
absolute value. This is the residual used in the one-loss inequality. -/
theorem sumOut_eq_spin {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hBY : Disjoint B Y) (E : Finset (Site L)) (i : Site L) :
    residualNorm (sumOut E (residualTable p B Y i)) =
      ∑ x : Site L → Bool, p x *
        |condSpinOn p (B ∪ (Y \ E)) i x - condSpinOn p B i x| := by
  have he := funext fun b => funext fun y => sumOut_residualTable p B Y E i b y
  rw [he]
  exact residualNorm_eq_prediction_diff hp (hBY.mono_right sdiff_subset) i

/-- S4, Eq. prior-loss, as a concrete gate comparison.  The set E is arbitrary,
provided that the candidate block remains in the available part of Y. -/
theorem prior_loss (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hYB : Disjoint Y B) (hiY : i ∉ Y) (hV : V ⊆ Y \ E)
    (hpos : 0 < V.card) (hM : V.card ≤ M) :
    SingleData M
      ((∑ v ∈ V, meanResidual L d B (Y \ insert v E) i) / (V.card : ℝ))
      (meanResidual L d B (Y \ E) i)
      (meanResidual L d B (Y \ (E ∪ V)) i) := by
  let C := (Y \ E) \ V
  have hVY : V ⊆ Y := hV.trans sdiff_subset
  have hkeep : C ∪ V = Y \ E := by
    rw [union_comm]
    exact union_sdiff_of_subset hV
  have hall : C = Y \ (E ∪ V) := by
    ext u
    simp only [C, mem_sdiff, mem_union]
    tauto
  have hone (v : Site L) (hv : v ∈ V) : C ∪ V.erase v = Y \ insert v E := by
    ext u
    by_cases huv : u = v
    · subst u
      simp [C, hv]
    · simpa only [mem_union, mem_sdiff, mem_erase, mem_insert, ne_eq, huv,
        not_false_eq_true, true_and, false_or] using Finset.ext_iff.mp hkeep u
  have hsum :
      (∑ v ∈ V, meanResidual L d B (C ∪ V.erase v) i) =
        ∑ v ∈ V, meanResidual L d B (Y \ insert v E) i :=
    sum_congr rfl fun v hv => by rw [hone v hv]
  have h := concrete_block_singleData (i0 := i) hL hd B C V
    (hYB.mono_left hVY) disjoint_sdiff_self_right (fun h => hiY (hVY h)) hpos hM
  rwa [hsum, hkeep, hall] at h

/-- Explicit inequality for a prescribed common rate. The average over V
means one uniform extra erasure, independently of the Haar circuit. -/
theorem prior_loss_le (hr : 0 < r) (hr' : r < 1) (hη : 0 ≤ η)
    (hu : ∀ k : ℕ, 0 < k → k ≤ M → η ≤ lossRate k r)
    (hL : 2 ≤ L) (hd : 2 ≤ d) (hYB : Disjoint Y B) (hiY : i ∉ Y)
    (hV : V ⊆ Y \ E) (hpos : 0 < V.card) (hM : V.card ≤ M) :
    (∑ v ∈ V, meanResidual L d B (Y \ insert v E) i) / (V.card : ℝ) ≤
      (1-η) * meanResidual L d B (Y \ E) i +
      η/r * meanResidual L d B (Y \ (E ∪ V)) i :=
  single_data hr hr' hη hu (prior_loss hL hd hYB hiY hV hpos hM)

end
end Paper.BlockDeletion
