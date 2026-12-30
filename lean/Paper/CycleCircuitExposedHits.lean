import Paper.CycleCircuitExposedAssign

/-!
# All required hits with a common set of missed blocks
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Exposed
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}


open ShellJoint (charge charge_signed hits test extra_hits test_iff)

variable {M : Finset (Site L)}

theorem all_hits (hd : threshold ≤ d) (hN : 1 ≤ N_of_Ld L d) (i j : ↥M)
    (W : Labels) (U : Point → Point) (D : Finset ↥M)
    (hw : W ⊆ grid (N_of_Ld L d))
    (hu : ∀ v ∈ W, U v ∈ grid (N_of_Ld L d)) (hs : ∀ v ∈ W, side v (U v))
    (hD : ∀ v ∈ W, region M d (U v) ⊆ D) :
    charge (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
      (fun p => W ⊆ active d (occupied p) ∧ Disjoint D (occupied p)) ≤
      2^W.card * (8 * exp (W.card * (-(d:ℝ)/5000000))) := by
  obtain ⟨T,hT,hsep,hsize⟩ := choose_residue W 5 (by decide)
  let Q := fun v (_ : ℕ) => region M d v
  let F := hits (W \ T) (fun _ => {0})
  let G := fun p : SupportPair ↥M => T ⊆ active d (occupied p)
  have he (p : SupportPair ↥M) :
      (W ⊆ active d (occupied p) ∧ Disjoint D (occupied p)) ↔
        G p ∧ Disjoint D (occupied p) ∧ test Q F (occupied p) := by
    rw [test_iff]
    simp only [Q,mem_singleton,forall_eq,←mem_active]
    constructor
    · exact fun ⟨h,h'⟩ => ⟨hT.trans h,h',fun _ hv => h (mem_sdiff.mp hv).1⟩
    · rintro ⟨h,h',h''⟩
      refine ⟨fun v hv => ?_,h'⟩
      by_cases ht : v ∈ T
      · exact h ht
      exact h'' v (mem_sdiff.mpr ⟨hv,ht⟩)
  have hb (D' : Finset ↥M) (h : D ⊆ D') :
      charge (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
        (fun p => G p ∧ Disjoint D' (occupied p)) ≤
        2^T.card * (8 * exp (T.card * (-(d:ℝ)/200000))) :=
    selected_cost hd hN i j T U D' (hT.trans hw) hsep (fun v hv => hu v (hT hv))
      (fun v hv => hs v (hT hv)) (fun v hv => (hD v (hT hv)).trans h)
  have hF : F.card = (W \ T).card := by simp [F,hits,card_sigma]
  rw [show (fun p => W ⊆ active d (occupied p) ∧ Disjoint D (occupied p)) =
    (fun p => G p ∧ Disjoint D (occupied p) ∧ test Q F (occupied p))
    from funext fun p => propext (he p)]
  refine (extra_hits (charge_signed (circuitSignedWalsh_flipLaw L d M) i j) Q F G D hb).trans ?_
  rw [hF,←mul_assoc,←pow_add,card_sdiff_add_card_eq_card hT]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (by norm_num)) (by positivity)
  have h : (W.card:ℝ) ≤ 5^2 * (T.card:ℝ) := by exact_mod_cast hsize
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (d:ℝ) by positivity)]

theorem prescribed_cost (hd : threshold ≤ d) (hN : 1 ≤ N_of_Ld L d) (i j : ↥M)
    (W Z : Labels) (hw : W ⊆ grid (N_of_Ld L d)) (hz : Z ⊆ grid (N_of_Ld L d))
    (hs : ∀ v ∈ W, ∃ u ∈ Z, side v u) :
    charge (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
      (fun p => W ⊆ active d (occupied p) ∧ ∀ v ∈ Z, v ∉ active d (occupied p)) ≤
      2^W.card * (8 * exp (W.card * (-(d:ℝ)/5000000))) := by
  let U (v : Point) := if h : v ∈ W then (hs v h).choose else v
  have hU (v : Point) (hv : v ∈ W) : U v ∈ Z ∧ side v (U v) := by
    unfold U
    rw [dif_pos hv]
    exact (hs v hv).choose_spec
  let D := Z.biUnion (region M d)
  have hD (v : Point) (hv : v ∈ W) : region M d (U v) ⊆ D :=
    subset_biUnion_of_mem (region M d) (hU v hv).1
  have he (S : Finset ↥M) : (∀ v ∈ Z, v ∉ active d S) ↔ Disjoint D S := by
    simp only [not_mem_active,D,disjoint_biUnion_left]
  simp_rw [he]
  exact all_hits hd hN i j W U D hw (fun v hv => hz (hU v hv).1)
    (fun v hv => (hU v hv).2) hD

end
end Paper.CycleCircuit.Exposed
