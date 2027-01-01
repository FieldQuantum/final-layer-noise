import Paper.RouteSignedMiss

/-!
# The determinant of a signed sum of shell tests

The equality is pointwise in arbitrary Walsh coefficients. Its proof uses
only finite distributivity. The norm estimate uses integrability of the
individual tests and the square-root triangle inequality.
-/
set_option autoImplicit false
namespace Paper.RouteSigned
open Finset Real MeasureTheory FinalLayer Paper.DepthProof Paper.ShellJoint Paper.ShellJoint.Walsh
open scoped Classical
noncomputable section

variable {I Ω α : Type*} [DecidableEq I] [Fintype I]
  {N : ℕ} {W : Finset Point} {Q : Point → ℕ → Finset I}

/-- Each summand uses the same u in both copies. -/
theorem det_linear (m : Ω → Finset I → ℝ) (i j : I) (u : Ω) (T : Finset α)
    (c : α → ℝ) (G : SupportPair I → Prop) (F : α → SupportPair I → Prop)
    (he : ∀ p, flag (G p) = ∑ t ∈ T, c t * flag (F t p)) :
    det m i j G u = ∑ t ∈ T, c t * det m i j (F t) u := by
  change (∑ p : SupportPair I, flag (G p) * kernel (m u) i j p) =
    ∑ t ∈ T, c t * ∑ p : SupportPair I, flag (F t p) * kernel (m u) i j p
  simp_rw [he, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

omit [Fintype I] in
theorem marked_expansion (hW : W ⊆ grid N) (Q : Point → ℕ → Finset I) (p : SupportPair I) :
    flag (W ⊆ defects N Q (occupied p)) =
      ∑ b ∈ branches N W, branchSign b.1 * flag (passes N Q b p) := by
  rw [← product_expansion hW, defect_product hW]
  by_cases h : W ⊆ defects N Q (occupied p) <;> simp [flag,mark,h]

theorem determinant_expansion (hW : W ⊆ grid N) (Q : Point → ℕ → Finset I)
    (m : Ω → Finset I → ℝ) (i j : I) (u : Ω) :
    signedSum (m u) i j (fun S => mark W (defects N Q S)) =
      ∑ b ∈ branches N W, branchSign b.1 * det m i j (passes N Q b) u := by
  rw [← det_linear m i j u _ _ (fun p => W ⊆ defects N Q (occupied p)) _ (marked_expansion hW Q)]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : W ⊆ defects N Q (occupied p) <;> simp [mark,h]

variable [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {m : Ω → Finset I → ℝ}

/-- Every coefficient is a unit in absolute value before grouping. No
positivity of the individual determinants or their sum is required. -/
theorem signed_charge (hf : FlipLaw ν m) (i j : I) (T : Finset α)
    (c : α → ℝ) (G : SupportPair I → Prop) (F : α → SupportPair I → Prop)
    (he : ∀ p, flag (G p) = ∑ t ∈ T, c t * flag (F t p))
    (hc : ∀ t ∈ T, |c t| = 1) :
    charge ν m i j G ≤ ∑ t ∈ T, charge ν m i j (F t) := by
  have hi (t : α) (_ : t ∈ T) :
      Integrable (fun u => Real.sqrt |det m i j (F t) u|) ν := det_integrable hf i j _
  unfold ShellJoint.charge
  rw [← integral_finset_sum _ hi]
  refine integral_mono (det_integrable hf i j G) (integrable_finset_sum _ hi) ?_
  intro u
  dsimp only
  rw [det_linear m i j u T c G F he]
  refine (root_sum _ _).trans_eq ?_
  exact sum_congr rfl fun t ht => by rw [abs_mul, hc t ht, one_mul]

theorem charge_expansion (hf : FlipLaw ν m) (i j : I) (hW : W ⊆ grid N)
    (Q : Point → ℕ → Finset I) :
    (∫ u, rootCost m i j (fun S => mark W (defects N Q S)) u ∂ν) ≤
      ∑ b ∈ branches N W, charge ν m i j (passes N Q b) := by
  rw [charge_mark]
  exact signed_charge hf i j (branches N W) (fun b => branchSign b.1) _ (passes N Q)
    (marked_expansion hW Q) (fun b _ => sign_abs b.1)

end
end Paper.RouteSigned
