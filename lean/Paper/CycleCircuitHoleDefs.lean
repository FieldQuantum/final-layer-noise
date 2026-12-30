import Paper.CycleCircuitPrior
import Paper.CycleCircuitDeterminant
import Paper.CoarseGrid

/-!
# Reducing the physical two-point observable to the averaged spin residual

The gates in this file are independent special-unitary gates, one per
time and edge of the matching schedule. The records carry their exact
Born probabilities in the prescribed product bases.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.SpecialUnitary Paper.DepthGeometry Paper.CoarseGrid
open Reveal
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} {F : Finset (Site L)} {i j : Site L}

/-- Ideal product-basis measurement law for a special-unitary circuit. -/
def measurement (σ : ℕ → Fin 4) (L d : ℕ) (W : Site L → Gate Qubit)
    (S : Index σ L d → SU4) : (Site L → Bool) → ℝ :=
  bornProb (applyAllSingles W (state σ L d (embed S)))

def specialCov (σ : ℕ → Fin 4) (L d : ℕ) (W : Site L → Gate Qubit)
    (F : Finset (Site L)) (i j : Site L) : ℝ :=
  ∫ S, averageCov (measurement σ L d W S) F i j ∂productHaar (Index σ L d)

def specialDelta (σ : ℕ → Fin 4) (L d : ℕ) (W : Site L → Gate Qubit)
    (F : Finset (Site L)) (i j : Site L) : ℝ :=
  ∫ S, delta (measurement σ L d W S) F i j ∂productHaar (Index σ L d)

/-- Exact identity of the two integrands with the one-site spin residual. -/
theorem measurement_cov_eq (σ : ℕ → Fin 4) (L d : ℕ) (W : Site L → Gate Qubit)
    (F : Finset (Site L)) (i j : Site L) (S : Index σ L d → SU4) :
    averageCov (measurement σ L d W S) F i j =
      spinCost F {j} i (measurement σ L d W S) := by
  unfold measurement spinCost
  rw [averageCov_eq_spin (bornProb_nonneg _), show insert j F = F ∪ {j} by ext; simp [or_comm]]

theorem specialCov_eq_delta (σ : ℕ → Fin 4) (L d : ℕ) (W : Site L → Gate Qubit)
    (F : Finset (Site L)) (i j : Site L) :
    specialCov σ L d W F i j = 2 * specialDelta σ L d W F i j := by
  unfold specialCov specialDelta measurement
  simp only [averageCov_eq_delta (bornProb_nonneg _), integral_const_mul]

theorem specialCov_transfer (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hj : j ∉ F) (i : Site L) :
    Integrable (fun S => averageCov (measurement σ L d W S) F i j)
      (productHaar (Index σ L d)) ∧
    specialCov σ L d W F i j = meanResidual σ L d F {j} i := by
  unfold specialCov
  simp only [measurement_cov_eq]
  exact specialSpin_transfer hσ hL hd W (disjoint_singleton_right.mpr hj) i

theorem specialDelta_integrable (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hj : j ∉ F) (i : Site L) :
    Integrable (fun S => delta (measurement σ L d W S) F i j)
      (productHaar (Index σ L d)) := by
  have h := (specialCov_transfer hσ hL hd W hj i).1
  refine (h.div_const 2).congr (Filter.Eventually.of_forall fun S => ?_)
  dsimp only
  unfold measurement
  rw [averageCov_eq_delta (bornProb_nonneg _)]
  ring

/-- Small-volume branch, independent of every geometric parameter. -/
theorem specialCov_le_one (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (hj : j ∉ F) (i : Site L) :
    specialCov σ L d W F i j ≤ 1 := by
  have h := (specialCov_transfer hσ hL hd W hj i).1
  unfold specialCov
  refine (integral_mono h (integrable_const (1:ℝ)) fun S => ?_).trans_eq ?_
  · unfold measurement
    rw [state_absorb_singles hσ hL hd]
    exact averageCov_le_one (born_nonneg σ L d _) (born_sum σ L d _) _ _ _
  · simp

theorem size_of_endpoints (hij : i ≠ j) : 2 ≤ L := by
  by_contra! h
  apply hij
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Maximum coordinate distance on the block grid. -/
def blockGap (a b : Point) : ℕ :=
  max (natDist a.1 b.1) (natDist a.2 b.2)

theorem blockGap_span (a b : Point) : spanAtLeast a b (blockGap a b) := by
  unfold blockGap natDist
  rcases max_choice ((a.1 - b.1) + (b.1 - a.1)) ((a.2 - b.2) + (b.2 - a.2)) with h | h
  · refine ⟨true, ?_⟩
    simp only [coord, ite_true]
    omega
  · refine ⟨false, ?_⟩
    simp only [coord, Bool.false_eq_true, ite_false]
    omega

/-- Distinct block rows or distinct block columns. -/
def separate (P : Labels) : Prop :=
  (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.1 ≠ b.1) ∨
  (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a.2 ≠ b.2)

end
end Paper.CycleCircuit
