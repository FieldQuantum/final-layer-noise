import Paper.ShellJointSpecial
import Paper.DepthProofThreshold

/-!
# Physical product-basis statements of SM depth-onecopy and depth-joint

The projections use the actual clipped shells. No moment or stopping
hypothesis is supplied by the caller. A depth of at least 550 layers
works in every cyclic order of the four matchings.
-/
set_option autoImplicit false
namespace Paper.ShellJoint
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.SpecialUnitary Paper.ShellTransfer Paper.DepthProof Walsh
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L d : ℕ} {σ : ℕ → Fin 4}

private theorem physical_size (hd : 550 ≤ d) (hn : 3 ≤ blocks L d) : 2 ≤ L := by
  have hc := cells_lower hd
  have hg : 1 ≤ groups L d := by unfold blocks at hn; omega
  unfold groups at hg
  rw [Nat.le_div_iff_mul_le (by positivity), one_mul] at hg
  exact (show 2 ≤ 3*cells d*(ell d+1) by nlinarith).trans hg

theorem depth_onecopy (hσ : Cyclic σ) (hd : 550 ≤ d) (hn : 3 ≤ blocks L d)
    (T : Tiling L d) (hfinal : NoSplit T (σ (d-1)))
    (R : Site L → Gate Qubit) (M : Finset (Site L))
    (V : Finset Point) (hV : V ⊆ grid (blocks L d))
    (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ¬touch v w)
    (A : Point → Finset ℕ) (hA : ∀ v ∈ V, A v ⊆ Icc 1 6000)
    (Z : Point → Finset ↥M)
    (hZ : ∀ v ∈ V, ∃ w ∈ grid (blocks L d), (w = v ∨ side v w) ∧
      ∃ a ∈ Icc 1 6000, Z v = measuredShell T M w a) :
    let f := fun U => signAverage M (projected (measuredShell T M) A Z V)
      (measurement σ L d R U)
    Integrable f (productHaar (Index σ L d)) ∧
      (∫ U, f U ∂productHaar (Index σ L d)) ≤
        ∏ v ∈ V, exp (scale d/2 * (2200 - 15*((A v).card:ℝ))) :=
  physical_single hσ (physical_size hd hn) (by omega) R (one_copy hσ hd hn T hfinal M)
    V hV hsep A hA Z hZ

theorem depth_joint (hσ : Cyclic σ) (hd : 550 ≤ d) (hn : 3 ≤ blocks L d)
    (T : Tiling L d) (hfinal : NoSplit T (σ (d-1)))
    (R : Site L → Gate Qubit) (M : Finset (Site L)) (i j : ↥M)
    (W : Finset Point) (hW : W ⊆ grid (blocks L d)) :
    let f := fun U => signAverage M
      (determinantRoot (blocks L d) (measuredShell T M) i j W) (measurement σ L d R U)
    Integrable f (productHaar (Index σ L d)) ∧
      (∫ U, f U ∂productHaar (Index σ L d)) ≤ 8*exp (-50*scale d*W.card) :=
  physical_joint hσ (physical_size hd hn) (by omega) R (joint_shells hσ hd hn T hfinal M i j)
    W hW

end
end Paper.ShellJoint
