import Paper.CycleCircuitHaar
import Paper.CycleCircuitSingle
import Paper.BlockDeletion

/-!
# Deletions after a fixed history in arbitrary product bases

In every term of the comparison the initial conditioning set is the same.
The output rotations are fixed before drawing the special-unitary gates.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.HaarMeasure Paper.DepthGeometry Paper.SpecialUnitary
noncomputable section

variable {σ : ℕ → Fin 4} {L d M : ℕ} {r η : ℝ}
variable {B C Y E V : Finset (Site L)} {i : Site L}

/-- The actual spin comparison is integrable, including records of zero mass. -/
theorem integrable_spin (hBC : Disjoint B C) (i : Site L) :
    Integrable (fun U => ∑ x : Site L → Bool, born σ L d U x *
      |condSpinOn (born σ L d U) (B ∪ C) i x - condSpinOn (born σ L d U) B i x|)
      (circuitHaar (Index σ L d)) := by
  simpa only [residualNorm_eq_prediction_diff (born_nonneg σ L d _) hBC i]
    using integrable_residualNorm (σ := σ) (d := d) B C i

/-- Haar average of the conditional-spin difference, with the Born weights. -/
theorem meanResidual_eq (hBC : Disjoint B C) (i : Site L) :
    meanResidual σ L d B C i =
      ∫ U, (∑ x : Site L → Bool, born σ L d U x *
        |condSpinOn (born σ L d U) (B ∪ C) i x - condSpinOn (born σ L d U) B i x|)
        ∂circuitHaar (Index σ L d) := by
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    residualNorm_eq_prediction_diff (born_nonneg σ L d U) hBC i)

/-- S4, Eq. prior-loss, as a concrete gate comparison.  The set E is arbitrary,
provided that the candidate block remains in the available part of Y. -/
theorem prior_loss (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hYB : Disjoint Y B) (hiY : i ∉ Y) (hV : V ⊆ Y \ E)
    (hpos : 0 < V.card) (hM : V.card ≤ M) :
    SingleData M
      ((∑ v ∈ V, meanResidual σ L d B (Y \ insert v E) i) / (V.card : ℝ))
      (meanResidual σ L d B (Y \ E) i)
      (meanResidual σ L d B (Y \ (E ∪ V)) i) := by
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
      (∑ v ∈ V, meanResidual σ L d B (C ∪ V.erase v) i) =
        ∑ v ∈ V, meanResidual σ L d B (Y \ insert v E) i :=
    sum_congr rfl fun v hv => by rw [hone v hv]
  have h := concrete_block_singleData (i0 := i) hσ hL hd B C V
    (hYB.mono_left hVY) disjoint_sdiff_self_right (fun h => hiY (hVY h)) hpos hM
  rwa [hsum, hkeep, hall] at h

/-- Explicit inequality for a prescribed common rate. The average over V
means one uniform extra erasure, independently of the Haar circuit. -/
theorem prior_loss_le (hr : 0 < r) (hr' : r < 1) (hη : 0 ≤ η)
    (hu : ∀ k : ℕ, 0 < k → k ≤ M → η ≤ lossRate k r)
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (hYB : Disjoint Y B) (hiY : i ∉ Y)
    (hV : V ⊆ Y \ E) (hpos : 0 < V.card) (hM : V.card ≤ M) :
    (∑ v ∈ V, meanResidual σ L d B (Y \ insert v E) i) / (V.card : ℝ) ≤
      (1-η) * meanResidual σ L d B (Y \ E) i +
      η/r * meanResidual σ L d B (Y \ (E ∪ V)) i :=
  single_data hr hr' hη hu (prior_loss hσ hL hd hYB hiY hV hpos hM)


def spinCost (B C : Finset (Site L)) (i : Site L) (p : (Site L → Bool) → ℝ) : ℝ :=
  ∑ x, p x * |condSpinOn p (B ∪ C) i x - condSpinOn p B i x|

def specialSpin (σ : ℕ → Fin 4) (L d : ℕ) (W : Site L → Gate Qubit)
    (B C : Finset (Site L)) (i : Site L) : ℝ :=
  ∫ S, spinCost B C i (bornProb (applyAllSingles W (state σ L d (embed S))))
    ∂productHaar (Index σ L d)

theorem specialSpin_transfer (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hBC : Disjoint B C) (i : Site L) :
    Integrable (fun S => spinCost B C i (bornProb (applyAllSingles W
      (state σ L d (embed S))))) (productHaar (Index σ L d)) ∧
    specialSpin σ L d W B C i = meanResidual σ L d B C i := by
  unfold specialSpin
  simp only [state_absorb_singles hσ hL hd]
  rw [meanResidual_eq hBC]
  exact born_transfer (spinCost B C i) (integrable_spin hBC i)
    (absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd) W)

theorem special_prior_loss (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hYB : Disjoint Y B) (hiY : i ∉ Y)
    (hV : V ⊆ Y \ E) (hpos : 0 < V.card) (hM : V.card ≤ M) :
    SingleData M
      ((∑ v ∈ V, specialSpin σ L d W B (Y \ insert v E) i) / (V.card : ℝ))
      (specialSpin σ L d W B (Y \ E) i)
      (specialSpin σ L d W B (Y \ (E ∪ V)) i) := by
  have he (D : Finset (Site L)) : specialSpin σ L d W B (Y \ D) i =
      meanResidual σ L d B (Y \ D) i :=
    (specialSpin_transfer hσ hL hd W (hYB.symm.mono_right sdiff_subset) i).2
  simp only [he]
  exact prior_loss hσ hL hd hYB hiY hV hpos hM

/-- The mixing rate can be fixed before the matching order, depth, size,
measurement bases and history are chosen. -/
theorem uniform_special_prior_loss (hM : 0 < M) (hr : 0 < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ (σ : ℕ → Fin 4) (L d : ℕ) (W : Site L → Gate Qubit)
      (B Y E V : Finset (Site L)) (i : Site L),
    Cyclic σ → 2 ≤ L → 4 ≤ d → Disjoint Y B → i ∉ Y →
    V ⊆ Y \ E → 0 < V.card → V.card ≤ M →
    (∑ v ∈ V, specialSpin σ L d W B (Y \ insert v E) i) / (V.card : ℝ) ≤
      (1-η) * specialSpin σ L d W B (Y \ E) i +
      η/r * specialSpin σ L d W B (Y \ (E ∪ V)) i := by
  obtain ⟨a,ha,ha',hb⟩ := BlockDeletion.uniform_single_data hM hr hr'
  refine ⟨a,ha,ha',?_⟩
  intro σ L d W B Y E V i hσ hL hd hYB hiY hV hpos hVM
  exact hb _ _ _ (special_prior_loss hσ hL hd W hYB hiY hV hpos hVM)

end
end Paper.CycleCircuit
