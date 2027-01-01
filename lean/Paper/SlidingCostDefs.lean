import Paper.BandGeometry
import Paper.MainTheorems

/-!
# Haar-averaged prediction shifts for arbitrary sets of reveals

The two orders of the band comparison share the same one-step identity.
Combining it with a triangle inequality on the Born-weighted predictions
gives a bound for a set of reveals, with a separate price for each site.
The statement allows any intermediate conditioning set in the given region.
-/

set_option autoImplicit false
namespace Paper.SlidingCost
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.Sampler Paper.SingleSiteConcrete
open Paper.MainTheorems Paper.BandGeometry Paper.CircuitDisintegration
noncomputable section

/-- The spin shift in the physical row comparison, already averaged over
gates and masks. Lost targets contribute zero. Conversion to TV is separate. -/
def cost (L d w : ℕ) (γ : ℝ) (i : Site L) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S *
    (if i ∈ univ \ S then
      meanResidual L d (retainedWindow (univ \ S) w i)
        (extendedWindow (univ \ S) d w i \ retainedWindow (univ \ S) w i) i
    else 0)

variable {L d : ℕ} {B C D : Finset (Site L)} {i j : Site L}

theorem meanResidual_empty (L d : ℕ) (B : Finset (Site L)) (i : Site L) :
    meanResidual L d B ∅ i = 0 := by
  have hz (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
      residualNorm (residualTable (circuitBorn L d U) B ∅ i) = 0 := by
    rw [residualNorm_eq_prediction_diff (circuitBorn_nonneg L d U) (disjoint_empty_right B) i]
    simp
  simp only [meanResidual, hz, integral_zero]

/-- Reveal C before D. Both steps are evaluated against the same Born law. -/
theorem meanResidual_union_le_add (i : Site L)
    (hbc : Disjoint B C) (hbd : Disjoint B D) (hcd : Disjoint C D) :
    meanResidual L d B (C ∪ D) i ≤
      meanResidual L d B C i + meanResidual L d (B ∪ C) D i := by
  have h₁ := integrable_residualNorm (d := d) B C i
  have h₂ := integrable_residualNorm (d := d) (B ∪ C) D i
  unfold meanResidual
  rw [← integral_add h₁ h₂]
  refine integral_mono (integrable_residualNorm B (C ∪ D) i) (h₁.add h₂) fun U => ?_
  have hp := circuitBorn_nonneg L d U
  dsimp only
  rw [residualNorm_eq_prediction_diff hp (disjoint_union_right.mpr ⟨hbc, hbd⟩) i,
    residualNorm_eq_prediction_diff hp hbc i,
    residualNorm_eq_prediction_diff hp (disjoint_union_left.mpr ⟨hbd, hcd⟩) i,
    ← union_assoc, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add, add_comm]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hp x)

/-- The exact spin shift of one revealed bit is the Haar-averaged
absolute covariance in the two-point estimate. -/
theorem meanResidual_singleton_eq_pairMean
    (hij : i ≠ j) (hiB : i ∉ B) (hjB : j ∉ B) :
    let S := insert i (insert j B)
    let a : ↥S := ⟨i, mem_insert_self _ _⟩
    let b : ↥S := ⟨j, mem_insert_of_mem (mem_insert_self _ _)⟩
    meanResidual L d B {j} i =
      pairMean (circuitFlipMeasure L d S)
        (fun u => Paper.CircuitDisintegration.marginalDist L d S u.1) Prod.snd a b := by
  dsimp only
  rw [pairMean_eq_integral_condCovOn B hij hiB hjB]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  have hp := circuitBorn_nonneg L d U
  rw [residualNorm_eq_prediction_diff hp (disjoint_singleton_right.mpr hjB) i]
  have H := revelation_history hp B i [j]
  have h : 0 < [j].length := by simp
  have he := reveal_l1 hp (H.reveals 0 h) (H.means 0 h.le) (H.means 1 h) (H.cov 0 h)
  simpa using he

/-- A per-site bound on every admissible one-bit reveal sums to a bound on
the full prediction shift. No hypothesis about a positive conditioning
probability is needed. -/
theorem meanResidual_le_sum {U : Site L → ℝ}
    (hBC : Disjoint B C) (hiB : i ∉ B) (hiC : i ∉ C)
    (hp : ∀ (S : Finset (Site L)) (a b : ↥S),
      a.val = i → b.val ∈ C → S ⊆ insert i (B ∪ C) →
      pairMean (circuitFlipMeasure L d S)
        (fun u => Paper.CircuitDisintegration.marginalDist L d S u.1) Prod.snd a b ≤ U b.val) :
    meanResidual L d B C i ≤ ∑ j ∈ C, U j := by
  induction C using Finset.induction_on with
  | empty => rw [meanResidual_empty, sum_empty]
  | @insert j C hj ih =>
    have hjB : j ∉ B := fun h => disjoint_left.mp hBC h (mem_insert_self _ _)
    have hbc : Disjoint B C := hBC.mono_right (subset_insert _ _)
    have hiC' : i ∉ C := fun h => hiC (mem_insert_of_mem h)
    have hij : i ≠ j := fun h => hiC (mem_insert.mpr (Or.inl h))
    have hsub : insert i (B ∪ C) ⊆ insert i (B ∪ insert j C) :=
      insert_subset_insert i (union_subset_union Subset.rfl (subset_insert _ _))
    have hprev := ih hbc hiC' (fun S a b ha hb hS =>
      hp S a b ha (mem_insert_of_mem hb) (hS.trans hsub))
    have hstep : meanResidual L d (B ∪ C) {j} i ≤ U j := by
      have hiF : i ∉ B ∪ C := by simp [hiB, hiC']
      have hjF : j ∉ B ∪ C := by simp [hjB, hj]
      rw [meanResidual_singleton_eq_pairMean hij hiF hjF]
      exact hp _ _ _ rfl (mem_insert_self _ _) (by rw [union_insert])
    rw [sum_insert hj, add_comm, show insert j C = C ∪ {j} by ext; simp [or_comm]]
    exact (meanResidual_union_le_add i hbc (disjoint_singleton_right.mpr hjB)
      (disjoint_singleton_right.mpr hj)).trans (add_le_add hprev hstep)

/-- Uniform-price specialization. -/
theorem meanResidual_le_card_mul {U : ℝ}
    (hBC : Disjoint B C) (hiB : i ∉ B) (hiC : i ∉ C)
    (hp : ∀ (S : Finset (Site L)) (a b : ↥S),
      a.val = i → b.val ∈ C → S ⊆ insert i (B ∪ C) →
      pairMean (circuitFlipMeasure L d S)
        (fun u => Paper.CircuitDisintegration.marginalDist L d S u.1) Prod.snd a b ≤ U) :
    meanResidual L d B C i ≤ (C.card : ℝ) * U := by
  simpa only [sum_const, nsmul_eq_mul] using
    meanResidual_le_sum (U := fun _ => U) hBC hiB hiC hp

end
end Paper.SlidingCost
