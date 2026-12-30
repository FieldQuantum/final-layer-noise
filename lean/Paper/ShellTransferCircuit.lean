import Paper.ShellTransferPair
import Paper.ShellTransferPartition
import Paper.CycleCircuitLightCone
import Paper.ShellCutCircuit
import Paper.DepthProofForward

/-!
# The shell transfer for physical Haar circuits

Sites of the measured set are joined in maximum-coordinate distance at
most twice the depth. Nonadjacent site sets have disjoint backward cones,
so the factorization needed by the signed exchange holds for the measured
Walsh coefficients at every fixed circuit and conditioning record.
-/

set_option autoImplicit false

namespace Paper.ShellTransfer

open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.ShellCut Paper.DepthProof
noncomputable section

abbrev Tiling (L d : ℕ) :=
  DepthGeometry.Partition L (blocks L d * cells d) (ell d)

variable {L d R : ℕ} {S : Finset (Site L)}

/-- Cell coordinates in the measured subsystem. -/
def measuredCell (P : Tiling L d) (S : Finset (Site L)) (x : ↥S) : Point :=
  siteCell P x.val

/-- The physical group label used for marking unread groups. -/
def groupOf (P : Tiling L d) (x : Site L) : Point :=
  parent 3 (parent (cells d) (siteCell P x))

theorem group_mem (hd : 550 ≤ d) (P : Tiling L d) (x : Site L) :
    groupOf P x ∈ grid (groups L d) := by
  have hK : 0 < cells d := lt_trans (by decide) (cells_lower hd)
  have h := parent_mem hK (siteCell_mem P x)
  refine parent_mem (by decide : 0 < 3) ?_
  rw [Nat.mul_comm (groups L d) 3]
  exact h

/-- The specified shell in a lattice clipped to the measured sites. -/
def measuredShell (P : Tiling L d) (S : Finset (Site L)) :=
  shell (cells d) (measuredCell P S)

abbrev Outcome (σ : ℕ → Fin 4) (d : ℕ) (S : Finset (Site L)) :=
  CycleCircuit.Gates σ L d × (↥S → Bool)

theorem factor_signed (σ : ℕ → Fin 4) (u : Outcome σ d S)
    (A B : Finset ↥S) (h : ∀ a ∈ A, ∀ b ∈ B, ¬nearSite d a.val b.val) :
    table σ L d S u (A ∪ B) = table σ L d S u A * table σ L d S u B := by
  have hd : Disjoint A B :=
    disjoint_left.mpr fun a ha hb => h a ha a hb (nearSite_refl d a.val)
  have hf : walsh (marginal σ L d S u.1) (A ∪ B) =
      walsh (marginal σ L d S u.1) A * walsh (marginal σ L d S u.1) B := by
    rw [walsh_marginal, image_union, walsh_marginal, walsh_marginal]
    refine CycleCircuit.light_cone_factorization σ L d u.1 ?_
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact far_gridDist (h x hx y hy)
  unfold table signedWalsh character
  rw [hf, prod_union hd]
  ring

/-- The shell hypothesis concerns the two-copy signed determinant. -/
def ShellEstimate (σ : ℕ → Fin 4) (P : Tiling L d) (S : Finset (Site L))
    (i j : ↥S) : Prop :=
  Joint (flipMeasure σ L d S) (table σ L d S) i j (grid (blocks L d))
    (defects (blocks L d) (measuredShell P S)) (exp (-50 * scale d))

/-- SM S11 transfer to the covariance bound, before the band comparisons.
The group-grid distance has rate one. The unread group rate is exactly
the logarithmic rate in the shell estimate. -/
theorem pair_of_joint (σ : ℕ → Fin 4) (hd : 550 ≤ d)
    (P : Tiling L d) (S : Finset (Site L)) (i j : ↥S)
    (J : ShellEstimate σ P S i j)
    (hs : spanAtLeast (groupOf P i.val) (groupOf P j.val) R)
    {A B : Finset Point}
    (hA : Unread (groups L d) (cells d) (measuredCell P S) true A)
    (hB : Unread (groups L d) (cells d) (measuredCell P S) false B) :
    pairMean (flipMeasure σ L d S) (fun u => marginal σ L d S u.1) Prod.snd i j ≤
      144 * exp 1 * ((groups L d : ℝ)^2 * exp (-(R:ℝ)) +
        exp (-beta (scale d) * ↑(max A.card B.card))) := by
  obtain ⟨hmi,hn⟩ := flipMeasure_cellEntries_mass_eq_one σ L d S i j
  exact larger_pair (E := fun a b : ↥S => nearSite d a.val b.val)
    (cell := measuredCell P S) (scale_ge hd) (cells_lower hd)
    (fun a => siteCell_mem P a.val) (fun _ _ h => siteCell_touch P (ell_gap hd) h)
    hs hA hB (fun u => marginal_nonneg σ L d S u.1) hmi hn (factor_signed σ) J

/-- The identity matching permutation recovers the original marginal law. -/
theorem pair_standard (hd : 550 ≤ d) (P : Tiling L d) (S : Finset (Site L))
    (i j : ↥S) (J : ShellEstimate CycleCircuit.standard P S i j)
    (hs : spanAtLeast (groupOf P i.val) (groupOf P j.val) R)
    {A B : Finset Point}
    (hA : Unread (groups L d) (cells d) (measuredCell P S) true A)
    (hB : Unread (groups L d) (cells d) (measuredCell P S) false B) :
    pairMean (CircuitDisintegration.circuitFlipMeasure L d S)
      (fun u => CircuitDisintegration.marginalDist L d S u.1) Prod.snd i j ≤
      144 * exp 1 * ((groups L d : ℝ)^2 * exp (-(R:ℝ)) +
        exp (-beta (scale d) * ↑(max A.card B.card))) :=
  pair_of_joint CycleCircuit.standard hd P S i j J hs hA hB

end
end Paper.ShellTransfer
