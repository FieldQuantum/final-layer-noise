import Paper.ReviewWholeBit
import Paper.ShellCutCircuit

/-!
# Physical S3 functionals for a cyclic schedule

Both copies use one measurement law, the same exterior signs and one
product of special-unitary Haar measures over gate occurrences. Uniform
dummy endpoint signs disappear in the conversion to bit probabilities.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.CircuitDisintegration Paper.CycleCircuit Paper.SpecialUnitary
open Paper.CycleCircuit.WalshCost (lawMean value signed D exterior cost productWeight
  root_integrable product_bound)
open Paper.ShellCut (flipMeasure table marginal table_flipLaw)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} {M : Finset (Site L)}

def coefficients (σ : ℕ → Fin 4) (d : ℕ) (M : Finset (Site L))
    (u : Gates σ L d × (↥M → Bool)) := walsh (marginal σ L d M u.1)

theorem flip (σ : ℕ → Fin 4) (d : ℕ) (M : Finset (Site L)) :
    FlipLaw (flipMeasure σ L d M) (fun u => signed (coefficients σ d M u) u.2) :=
  table_flipLaw σ L d M

theorem signs (σ : ℕ → Fin 4) (d : ℕ) (M : Finset (Site L)) (i : ↥M) :
    Measurable (fun u : Gates σ L d × (↥M → Bool) => u.2 i) :=
  (measurable_pi_apply i).comp measurable_snd

theorem transfer (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (F : (Finset ↥M → ℝ) → (↥M → Bool) → ℝ)
    (hi : Integrable (fun u => F (coefficients σ d M u) u.2) (flipMeasure σ L d M)) :
    Integrable (fun S => lawMean M F (measurement σ L d R S))
      (productHaar (Index σ L d)) ∧
    (∫ S, lawMean M F (measurement σ L d R S) ∂productHaar (Index σ L d)) =
      ∫ u, F (coefficients σ d M u) u.2 ∂flipMeasure σ L d M := by
  unfold flipMeasure at hi ⊢
  rw [integral_prod _ hi]
  unfold measurement
  simp only [state_absorb_singles hσ hL hd]
  exact born_transfer (σ := σ) (L := L) (d := d) (lawMean M F)
    hi.integral_prod_left (absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd) R)

def L1 (σ : ℕ → Fin 4) (d : ℕ) (R : Site L → Gate Qubit) (M : Finset (Site L))
    (g : Finset ↥M → ℝ) :=
  ∫ S, lawMean M (fun m z => |value m g z|) (measurement σ L d R S)
    ∂productHaar (Index σ L d)

def Lcost (σ : ℕ → Fin 4) (d : ℕ) (R : Site L → Gate Qubit) (M : Finset (Site L))
    (i j : ↥M) (g : SupportPair ↥M → ℝ) :=
  ∫ S, lawMean M (fun m z => √|D (exterior m z i j) i j g|)
    (measurement σ L d R S) ∂productHaar (Index σ L d)

theorem L1_eq (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (g : Finset ↥M → ℝ) :
    Integrable (fun S => lawMean M (fun m z => |value m g z|) (measurement σ L d R S))
      (productHaar (Index σ L d)) ∧
    L1 σ d R M g = avgNorm (flipMeasure σ L d M) (scaleCoeff (table σ L d M) g) :=
  transfer hσ hL hd R (fun m z => |value m g z|)
    (stat_int (flip_stat (flip_scaled (table_flipLaw σ L d M) g))).abs

theorem Lcost_eq (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (i j : ↥M) (g : SupportPair ↥M → ℝ) :
    Integrable (fun S => lawMean M (fun m z => √|D (exterior m z i j) i j g|)
      (measurement σ L d R S)) (productHaar (Index σ L d)) ∧
    Lcost σ d R M i j g = cost (flipMeasure σ L d M) (coefficients σ d M) Prod.snd i j g :=
  transfer hσ hL hd R (fun m z => √|D (exterior m z i j) i j g|)
    (root_integrable (flip σ d M) (signs σ d M) i j g)

/-- No selected center in one copy entails no penalty for that copy. -/
theorem empty_norm (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (M : Finset (Site L)) :
    L1 σ d R M (fun _ => 1) = 1 := by
  rw [(L1_eq hσ hL hd R _).2]
  have he : scaleCoeff (table σ L d M) (fun _ => 1) = table σ L d M := by
    funext u S
    simp [scaleCoeff]
  rw [he,ShellCut.table_avgNorm_eq_one]

theorem physical_product (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (g h : Finset ↥M → ℝ) :
    Lcost σ d R M i j (productWeight g h) ≤ 8 * √(L1 σ d R M g * L1 σ d R M h) := by
  rw [(Lcost_eq hσ hL hd R i j _).2,(L1_eq hσ hL hd R g).2,(L1_eq hσ hL hd R h).2]
  exact (product_bound (flip σ d M) (signs σ d M) hij g h).2

def bitSum (σ : ℕ → Fin 4) (d : ℕ) (R : Site L → Gate Qubit) (M : Finset (Site L))
    (i j : ↥M) (g : SupportPair ↥M → ℝ) (S : Index σ L d → SU4) :=
  ∑ z, √|ReviewWhole.bitD (walsh (Local.Plan.subLaw M (measurement σ L d R S))) i j g z|

theorem bit_normalization (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j) (g : SupportPair ↥M → ℝ) :
    Integrable (bitSum σ d R M i j g) (productHaar (Index σ L d)) ∧
    (∫ S, bitSum σ d R M i j g S ∂productHaar (Index σ L d)) =
      (1/4:ℝ) * Lcost σ d R M i j g := by
  have he : bitSum σ d R M i j g =
      fun S => (1/4:ℝ) * lawMean M (fun m z => √|D (exterior m z i j) i j g|)
        (measurement σ L d R S) := funext fun _ => ReviewWhole.bit_sum _ hij g
  rw [he,integral_const_mul]
  exact ⟨(Lcost_eq hσ hL hd R i j g).1.const_mul _,rfl⟩

/-- The fixed-order functionals are recovered on the identity schedule. -/
theorem standard_functionals (d : ℕ) (R : Site L → Gate Qubit) (i j : ↥M) :
    L1 standard d R M = WalshCost.L1 d R M ∧
    Lcost standard d R M i j = WalshCost.Lcost d R M i j ∧
    bitSum standard d R M i j = ReviewWhole.bitSum d R M i j := ⟨rfl,rfl,rfl⟩

end
end Paper.RouteRectangles
