import Paper.AllToAllPairTrace

/-! # Compatibility of the two-copy Haar update with determinant one

The operator on the pair of copies is unchanged by a phase of the
physical gate. A singleton version of the product-measure transfer
therefore identifies its SU(4) average with its U(4) average. -/
set_option autoImplicit false

namespace Paper.AllToAll
open FinalLayer MeasureTheory Paper.HaarMeasure Paper.SpecialUnitary
open scoped Kronecker
noncomputable section

theorem rotateCopies_phase (A : Mat PairCopies) {U W : Gate EdgeSpace}
    {z : ℂ} (hz : ‖z‖ = 1) (hw : W.val = z • U.val) :
    rotateCopies W A = rotateCopies U A := by
  have hc : star z * z = 1 := by rw [Complex.star_def,Complex.conj_mul',hz]; norm_num
  have h : star z * star z * (z * z) = 1 := by rw [mul_mul_mul_comm,hc,one_mul]
  rw [rotateCopies,hw,star_smul,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,
    Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,smul_smul,h,one_smul,rotateCopies]

theorem single_gate_transfer {f : Gate EdgeSpace → ℝ} (hf : Continuous f)
    (hp : ∀ W U : Gate EdgeSpace, ∀ z : ℂ, ‖z‖ = 1 → W.val = z • U.val → f W = f U) :
    (∫ S, f S.val ∂haarSU4) = ∫ U, f U ∂haarU4 := by
  let F (U : Unit → Gate EdgeSpace) := f (U ())
  have hi : Integrable F (circuitHaar Unit) :=
    (hf.comp (continuous_apply ())).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : ∀ W U, SamePhase W U → F W = F U := by
    intro W U h
    obtain ⟨z,hz,hw⟩ := h ()
    exact hp _ _ z hz hw
  have h := (transfer hi he 1).2
  simp only [one_mul] at h
  exact ((measurePreserving_funUnique haarSU4 Unit).integral_comp'
    (fun S => f S.val)).symm.trans
      (h.trans ((measurePreserving_funUnique haarU4 Unit).integral_comp' f))

def suPairTwirl (M : Mat PairCopies) : Mat PairCopies :=
  Matrix.of fun i j => ∫ S, rotateCopies S.val M i j ∂haarSU4

theorem suPairTwirl_eq (M : Mat PairCopies) : suPairTwirl M = pairTwirl M := by
  ext i j
  have hc : Continuous (fun S : SU4 => rotateCopies S.val M i j) :=
    (continuous_pair_rotate M i j).comp continuous_subtype_val
  have hi : Integrable (fun S : SU4 => rotateCopies S.val M i j) haarSU4 :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (L : ℂ →L[ℝ] ℝ) : L (suPairTwirl M i j) = L (pairTwirl M i j) := by
    rw [suPairTwirl,pairTwirl,Matrix.of_apply,Matrix.of_apply,
      ← L.integral_comp_comm hi,← L.integral_comp_comm (integrable_pair_rotate M i j)]
    exact single_gate_transfer (L.continuous.comp (continuous_pair_rotate M i j))
      fun W U z hz hw => congrArg (fun B : Mat PairCopies => L (B i j))
        (rotateCopies_phase M hz hw)
  exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)

theorem suPairTwirl_update :
    suPairTwirl 1 = 1 ∧ suPairTwirl (copySwap EdgeSpace) = copySwap EdgeSpace ∧
    ∀ b, suPairTwirl (wireSwap b) = (2/5:ℂ) • (1 : Mat PairCopies) +
      (2/5:ℂ) • copySwap EdgeSpace := by
  simp_rw [suPairTwirl_eq]
  exact ⟨pairTwirl_fixed.1,pairTwirl_fixed.2,pairTwirl_wire⟩

theorem haarSU4_right : haarSU4.IsMulRightInvariant := by
  constructor
  intro g
  have h := measurePreserving_funUnique haarSU4 Unit
  have hp : MeasurePreserving (fun S : SU4 => S*g) haarSU4 haarSU4 :=
    h.comp ((su_right_preserving (fun _ : Unit => g)).comp h.symm)
  exact hp.map_eq

theorem haarSU4_inv : haarSU4.IsInvInvariant := by
  haveI := haarSU4_right
  haveI : SecondCountableTopology SU4 :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  haveI : IsProbabilityMeasure haarSU4.inv :=
    isProbabilityMeasure_map (measurable_inv.aemeasurable)
  constructor
  have h := Measure.isMulLeftInvariant_eq_smul haarSU4.inv haarSU4
  have hu := congrArg (fun μ : Measure SU4 => μ Set.univ) h
  simp only [measure_univ,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,mul_one] at hu
  have hone : Measure.haarScalarFactor haarSU4.inv haarSU4 = 1 := by
    rw [← ENNReal.coe_inj]
    simpa using hu.symm
  rw [h,hone,one_smul]

/-- The state update uses the gate on the left and its adjoint on the right.
It has the same Haar average as the observable update. -/
def forwardTwirl (M : Mat PairCopies) : Mat PairCopies :=
  Matrix.of fun i j => ∫ S, (((S.val.val ⊗ₖ S.val.val) * M *
    (star S.val.val ⊗ₖ star S.val.val)) i j) ∂haarSU4

theorem forwardTwirl_eq (M : Mat PairCopies) : forwardTwirl M = suPairTwirl M := by
  haveI := haarSU4_inv
  ext i j
  have h (S : SU4) : rotateCopies (S⁻¹).val M = (S.val.val ⊗ₖ S.val.val) * M *
      (star S.val.val ⊗ₖ star S.val.val) := by
    rw [rotateCopies,show (S⁻¹).val.val = star S.val.val from rfl,star_star]
  have he := integral_inv_eq_self (fun S : SU4 => rotateCopies S.val M i j) haarSU4
  simp_rw [h] at he
  exact he

theorem forwardTwirl_update :
    forwardTwirl 1 = 1 ∧ forwardTwirl (copySwap EdgeSpace) = copySwap EdgeSpace ∧
    ∀ b, forwardTwirl (wireSwap b) = (2/5:ℂ) • (1 : Mat PairCopies) +
      (2/5:ℂ) • copySwap EdgeSpace := by
  simp_rw [forwardTwirl_eq]
  exact suPairTwirl_update

end
end Paper.AllToAll
