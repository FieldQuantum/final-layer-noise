import Paper.ShellJointWalsh
import Paper.ShellCutCircuit
import Paper.CycleCircuitHoleDefs

/-!
# The signed shell multipliers in the product SU(4) ensemble

The inner integral uses uniformly random Walsh signs. The outer integral
uses the actual independent special-unitary gates, and the readout can be
in any fixed product basis.
-/
set_option autoImplicit false
namespace Paper.ShellJoint.Walsh
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ShellCut Paper.SpecialUnitary
open Paper.DepthGeometry (Cyclic)
open Paper.CircuitDisintegration (unifBool)
open scoped Classical
noncomputable section

variable {L d : ℕ} {σ : ℕ → Fin 4} {M : Finset (Site L)}

/-- Marginal of an arbitrary measurement law on M. -/
def reduced (M : Finset (Site L)) (p : (Site L → Bool) → ℝ) (y : ↥M → Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun x => ∀ i : ↥M, x i.val = y i), p x

/-- The uniform-sign average at a fixed measurement law. -/
def signAverage (M : Finset (Site L)) (F : (Finset ↥M → ℝ) → ℝ)
    (p : (Site L → Bool) → ℝ) : ℝ :=
  ∫ z, F (signedWalsh (reduced M p) z) ∂unifBool ↥M

/-- Integrable Walsh statistics transfer before any estimate is applied. -/
theorem transfer_average (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (F : (Finset ↥M → ℝ) → ℝ)
    (hi : Integrable (fun u => F (table σ L d M u)) (flipMeasure σ L d M)) :
    Integrable (fun U => signAverage M F (measurement σ L d R U))
      (productHaar (Index σ L d)) ∧
    (∫ U, signAverage M F (measurement σ L d R U) ∂productHaar (Index σ L d)) =
      ∫ u, F (table σ L d M u) ∂flipMeasure σ L d M := by
  unfold flipMeasure at hi ⊢
  rw [integral_prod _ hi]
  unfold measurement
  simp only [state_absorb_singles hσ hL hd]
  exact born_transfer (σ := σ) (L := L) (d := d) (signAverage M F)
    hi.integral_prod_left (absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd) R)

/-- Absolute value of the single-copy projected Walsh series. -/
def projected {I : Type*} [DecidableEq I] [Fintype I] (Q : Point → ℕ → Finset I)
    (A : Point → Finset ℕ) (Z : Point → Finset I) (V : Finset Point)
    (m : Finset I → ℝ) : ℝ := |∑ S, m S * ∏ v ∈ V, P Q A Z v S|

/-- Square root of the absolute value of the two-copy determinant. -/
def determinantRoot {I : Type*} [DecidableEq I] [Fintype I] (N : ℕ)
    (Q : Point → ℕ → Finset I) (i j : I) (W : Finset Point)
    (m : Finset I → ℝ) : ℝ :=
  Real.sqrt |∑ p : SupportPair I, (∏ v ∈ W, defect N Q v p) * kernel m i j p|

variable {N : ℕ} {Q : Point → ℕ → Finset ↥M} {i j : ↥M} {x : ℝ}

theorem physical_single (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (hc : OneCopy (flipMeasure σ L d M) (table σ L d M) N Q x)
    (V : Finset Point) (hV : V ⊆ grid N)
    (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w)
    (A : Point → Finset ℕ) (hA : ∀ v ∈ V, A v ⊆ Icc 1 6000)
    (Z : Point → Finset ↥M)
    (hZ : ∀ v ∈ V, ∃ w ∈ grid N, (w = v ∨ side v w) ∧ ∃ a ∈ Icc 1 6000, Z v = Q w a) :
    let f := fun U => signAverage M (projected Q A Z V) (measurement σ L d R U)
    Integrable f (productHaar (Index σ L d)) ∧
      (∫ U, f U ∂productHaar (Index σ L d)) ≤
        ∏ v ∈ V, exp (x/2 * (2200 - 15*((A v).card:ℝ))) := by
  have ht := transfer_average hσ hL hd R (projected Q A Z V)
    (stat_int (flip_stat (flip_scaled (table_flipLaw σ L d M)
      (fun S => ∏ v ∈ V, P Q A Z v S)))).abs
  exact ⟨ht.1,ht.2.le.trans (single_bound hc V hV hsep A hA Z hZ)⟩

theorem physical_joint (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit)
    (hj : Joint (flipMeasure σ L d M) (table σ L d M) i j (grid N)
      (DepthProof.defects N Q) (exp (-50*x)))
    (W : Finset Point) (hW : W ⊆ grid N) :
    let f := fun U => signAverage M (determinantRoot N Q i j W) (measurement σ L d R U)
    Integrable f (productHaar (Index σ L d)) ∧
      (∫ U, f U ∂productHaar (Index σ L d)) ≤ 8*exp (-50*x*W.card) := by
  have hi : Integrable (fun u => determinantRoot N Q i j W (table σ L d M u))
      (flipMeasure σ L d M) := by
    simp only [determinantRoot,defect_product hW]
    exact hj.integrable (fun S => mark W (DepthProof.defects N Q S))
  have ht := transfer_average hσ hL hd R _ hi
  exact ⟨ht.1,ht.2.le.trans (joint_bound hj W hW)⟩

end
end Paper.ShellJoint.Walsh
