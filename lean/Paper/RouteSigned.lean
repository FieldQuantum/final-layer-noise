import Paper.RouteSignedCost
import Paper.ShellJointSpecial
import Paper.DepthProofThreshold

/-!
# Static shell expansion for the measured circuit

At fixed gates and signs the signed Walsh determinant is a finite sum over
the surviving choices of failed neighbors and first misses. For the Haar
bound we use the physical one-copy theorem and the explicit binary split.
-/
set_option autoImplicit false
namespace Paper.RouteSigned
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.SpecialUnitary Paper.ShellTransfer Paper.DepthProof Paper.ShellJoint
open Paper.ShellJoint.Walsh Paper.ShellCut
open Paper.DepthGeometry (Cyclic)
open scoped Classical
noncomputable section

variable {L d : ℕ} {σ : ℕ → Fin 4} {W : Finset Point}

/-- The exact signed sum in any fixed product measurement basis. The same
gate realization and the same signs are used throughout the expansion. -/
theorem physical_expansion (T : Tiling L d) (R : Site L → Gate Qubit) (S : Finset (Site L))
    (i j : ↥S) (hW : W ⊆ grid (blocks L d)) (U : Index σ L d → SU4) (z : ↥S → Bool) :
    let m := signedWalsh (reduced S (measurement σ L d R U))
    let Q := measuredShell T S
    (∑ p : SupportPair ↥S, (∏ v ∈ W, defect (blocks L d) Q v p) * kernel (m z) i j p) =
      ∑ b ∈ branches (blocks L d) W, branchSign b.1 * det m i j (passes (blocks L d) Q b) z := by
  simp_rw [defect_product hW]
  exact determinant_expansion hW _ _ i j z

/-- The static argument gives the actual branch count and its uniform
upper bound for the measured shells in the product SU(4) ensemble. -/
theorem physical_counted (hσ : Cyclic σ) (hd : 550 ≤ d) (hn : 3 ≤ blocks L d)
    (T : Tiling L d) (hfinal : NoSplit T (σ (d-1)))
    (R : Site L → Gate Qubit) (S : Finset (Site L)) (i j : ↥S)
    (hW : W ⊆ grid (blocks L d)) :
    let f := fun U => signAverage S
      (determinantRoot (blocks L d) (measuredShell T S) i j W) (measurement σ L d R U)
    let bound := ((branches (blocks L d) W).card : ℝ) * branchBudget (scale d) W.card
    Integrable f (productHaar (Index σ L d)) ∧
      (∫ U, f U ∂productHaar (Index σ L d)) ≤ bound ∧
      bound ≤ 8 * exp (-(5361/100:ℝ) * scale d * W.card) := by
  have hL : 2 ≤ L := by
    have hp : 0 < blocks L d * cells d :=
      Nat.mul_pos (by omega) (lt_trans (by decide) (cells_lower hd))
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have h := (T.width true k (by omega)).1
    rw [Nat.succ_eq_add_one] at hk
    rw [← hk,T.finish] at h
    have := ell_lower hd
    omega
  have hf := table_flipLaw σ L d S
  have hi : Integrable (fun u => determinantRoot (blocks L d) (measuredShell T S) i j W
      (table σ L d S u)) (flipMeasure σ L d S) := by
    simp only [determinantRoot, defect_product hW]
    exact cost_integrable hf.bounded i j (fun X => mark W (defects (blocks L d) (measuredShell T S) X))
  have ht := transfer_average hσ hL (by omega) R _ hi
  refine ⟨ht.1,ht.2.le.trans ?_,?_⟩
  · simp only [determinantRoot, defect_product hW]
    exact counted_cost (scale_ge hd) hf (one_copy hσ hd hn T hfinal S) i j hW
  · rw [mul_comm (-(5361/100:ℝ) * scale d), exp_nat_mul]
    exact counted_le_total (scale d) (blocks L d) W

end
end Paper.RouteSigned
