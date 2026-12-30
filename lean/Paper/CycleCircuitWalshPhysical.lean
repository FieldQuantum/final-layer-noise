import Paper.CycleCircuitWalshCost

/-!
# The physical S3 one-copy and two-copy functionals

Only signs outside the two endpoints enter the determinant. The two
dummy signs are integrated out by the normalized uniform measure.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.WalshCost
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.CircuitDisintegration
open scoped Classical
noncomputable section

variable {I Ω : Type} [DecidableEq I] [Fintype I]

open Paper.SpecialUnitary

variable {L d : ℕ} {M : Finset (Site L)}

abbrev Sample (L d : ℕ) (M : Finset (Site L)) :=
  (Fin (circuitEdges L d).length → Gate EdgeSpace) × (↥M → Bool)

def coeff (L d : ℕ) (M : Finset (Site L)) (u : Sample L d M) :=
  walsh (marginalDist L d M u.1)

def signs (L d : ℕ) (M : Finset (Site L)) (u : Sample L d M) := u.2

theorem flip (L d : ℕ) (M : Finset (Site L)) :
    FlipLaw (circuitFlipMeasure L d M) (fun u => signed (coeff L d M u) (signs L d M u)) :=
  circuitSignedWalsh_flipLaw L d M

theorem measurable_signs (L d : ℕ) (M : Finset (Site L)) (i : ↥M) :
    Measurable (fun u => signs L d M u i) :=
  (measurable_pi_apply i).comp measurable_snd

def lawMean (M : Finset (Site L)) (F : (Finset ↥M → ℝ) → (↥M → Bool) → ℝ)
    (p : (Site L → Bool) → ℝ) : ℝ :=
  ∫ z, F (walsh (Local.Plan.subLaw M p)) z ∂unifBool ↥M

theorem transfer (hL : 2 ≤ L) (hd : 4 ≤ d)
    (R : Site L → Gate Qubit) (F : (Finset ↥M → ℝ) → (↥M → Bool) → ℝ)
    (hi : Integrable (fun u => F (coeff L d M u) (signs L d M u)) (circuitFlipMeasure L d M)) :
    Integrable (fun S => lawMean M F (measurement standard L d R S))
      (productHaar (Index standard L d)) ∧
    (∫ S, lawMean M F (measurement standard L d R S) ∂productHaar (Index standard L d)) =
      ∫ u, F (coeff L d M u) (signs L d M u) ∂circuitFlipMeasure L d M := by
  unfold circuitFlipMeasure at hi ⊢
  rw [integral_prod _ hi]
  unfold measurement
  simp only [state_absorb_singles standard_cyclic hL hd]
  exact born_transfer (σ := standard) (L := L) (d := d) (lawMean M F)
    hi.integral_prod_left (absorbFactor (edges standard L d)
      (edges_touching_nonempty standard_cyclic hL hd) R)

def L1 (d : ℕ) (R : Site L → Gate Qubit) (M : Finset (Site L)) (g : Finset ↥M → ℝ) :=
  ∫ S, lawMean M (fun m z => |value m g z|) (measurement standard L d R S)
    ∂productHaar (Index standard L d)

def Lcost (d : ℕ) (R : Site L → Gate Qubit) (M : Finset (Site L)) (i j : ↥M)
    (g : SupportPair ↥M → ℝ) :=
  ∫ S, lawMean M (fun m z => Real.sqrt |D (exterior m z i j) i j g|)
    (measurement standard L d R S) ∂productHaar (Index standard L d)

theorem L1_eq (hL : 2 ≤ L) (hd : 4 ≤ d) (R : Site L → Gate Qubit) (g : Finset ↥M → ℝ) :
    L1 d R M g = avgNorm (circuitFlipMeasure L d M) (table (coeff L d M) (signs L d M) g) :=
  (transfer hL hd R (fun m z => |value m g z|)
    (stat_int (flip_stat (flip_scaled (flip L d M) g))).abs).2

theorem Lcost_eq (hL : 2 ≤ L) (hd : 4 ≤ d) (R : Site L → Gate Qubit)
    (i j : ↥M) (g : SupportPair ↥M → ℝ) :
    Lcost d R M i j g = cost (circuitFlipMeasure L d M) (coeff L d M) (signs L d M) i j g :=
  (transfer hL hd R (fun m z => Real.sqrt |D (exterior m z i j) i j g|)
    (root_integrable (flip L d M) (measurable_signs L d M) i j g)).2

theorem physical_product (hL : 2 ≤ L) (hd : 4 ≤ d) (R : Site L → Gate Qubit)
    {i j : ↥M} (hij : i ≠ j) (g h : Finset ↥M → ℝ) :
    Lcost d R M i j (productWeight g h) ≤ 8 * Real.sqrt (L1 d R M g * L1 d R M h) := by
  rw [Lcost_eq hL hd,L1_eq hL hd,L1_eq hL hd]
  exact (product_bound (flip L d M) (measurable_signs L d M) hij g h).2

theorem size (hd : Local.threshold ≤ d) (hN : 1 ≤ N_of_Ld L d) :
    2 ≤ L ∧ 4 ≤ d := by
  have hd₀ := Local.depth_large hd
  have hk := K_of_d_pos (by omega : 1 ≤ d)
  unfold N_of_Ld at hN
  rw [Nat.le_div_iff_mul_le (by positivity)] at hN
  exact ⟨le_trans (by nlinarith : 2 ≤ 1 * (20*d*K_of_d d)) hN,by omega⟩

def sideWeight (d : ℕ) (M : Finset (Site L)) (v u : Point) (S : Finset ↥M) :=
  ShellJoint.flag (v ∈ Exposed.active d S ∧ u ∉ Exposed.active d S)

def defectWeight (d : ℕ) (M : Finset (Site L)) (v : Point) (p : SupportPair ↥M) :=
  ShellJoint.flag (v ∈ Exposed.defects d (occupied p))

theorem physical_sides (hd : Local.threshold ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (R : Site L → Gate Qubit) (M : Finset (Site L)) (W : Labels) (U : Point → Point)
    (hw : W ⊆ grid (N_of_Ld L d)) (hsep : separated 5 W)
    (hu : ∀ v ∈ W, U v ∈ grid (N_of_Ld L d)) (hs : ∀ v ∈ W, side v (U v)) :
    L1 d R M (fun S => ∏ v ∈ W, sideWeight d M v (U v) S) ≤
      exp (-(d:ℝ)/100000 * W.card) := by
  obtain ⟨hL,hd₄⟩ := size hd hN
  rw [L1_eq hL hd₄,mul_comm _ (W.card:ℝ),exp_nat_mul]
  have he (S : Finset ↥M) : (∏ v ∈ W, sideWeight d M v (U v) S) =
      ShellJoint.flag (∀ v ∈ W, Exposed.selected (K_of_d d) v (U v) (Exposed.pattern d S)) := by
    rw [ShellJoint.flag_all]
    exact prod_congr rfl fun v _ => by
      rw [Exposed.selected_iff_active (by omega) hN]; rfl
  simp_rw [he]
  exact Exposed.one_copy hd hN M W U hw hsep hu hs

theorem physical_joint (hd : Local.threshold ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (R : Site L → Gate Qubit) (i j : ↥M) (W : Labels) (hw : W ⊆ grid (N_of_Ld L d)) :
    Lcost d R M i j (fun p => ∏ v ∈ W, defectWeight d M v p) ≤
      8 * exp (-(d:ℝ)/10000000 * W.card) := by
  obtain ⟨hL,hd₄⟩ := size hd hN
  have he : (fun p => ∏ v ∈ W, defectWeight d M v p) =
      unionWeight (fun S => mark W (Exposed.defects d S)) := by
    funext p
    unfold defectWeight unionWeight
    dsimp only
    rw [←ShellJoint.flag_all,mark,ShellJoint.flag]
    by_cases h : W ⊆ Exposed.defects d (occupied p)
    · rw [if_pos h,if_pos (Finset.subset_iff.mp h)]
    · rw [if_neg h,if_neg (fun hh => h (Finset.subset_iff.mpr hh))]
  rw [he,Lcost_eq hL hd₄,cost_union,mul_comm _ (W.card:ℝ),exp_nat_mul]
  exact Exposed.defect_cost hd hN i j W hw

end
end Paper.CycleCircuit.WalshCost
