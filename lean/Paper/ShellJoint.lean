import Paper.ShellJointNeighbors

/-!
# SM S11, from one-copy shell suppression to the two-copy determinant

The operator calculation is for an arbitrary signed Walsh family with a
measure-preserving flip for each measured bit. The specific shell geometry
enters via the one-copy inequality. No independence between copies is used.
-/
set_option autoImplicit false
namespace Paper.ShellJoint
open Finset Real MeasureTheory FinalLayer Paper.DepthProof
noncomputable section

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {m : Ω → Finset I → ℝ}
  {N : ℕ} {Q : Point → ℕ → Finset I} {x : ℝ}

/-- The numerical margin before rounding the exponent down to 50. -/
theorem joint_strong (hx : 1 ≤ x) (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x)
    (i j : I) :
    Joint ν m i j (grid N) (defects N Q) (exp (-(5361/100:ℝ)*x)) := by
  refine ⟨?_,cost_integrable hf.bounded i j,fun _ hW => defect_cost hx hf hc i j hW⟩
  intro S v hv
  simp only [DepthProof.defects, DepthProof.active, mem_filter] at hv
  exact hv.1.1

/-- SM S11 depth-joint, with x = d/550 in the physical application. -/
theorem joint (hx : 1 ≤ x) (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x)
    (i j : I) :
    Joint ν m i j (grid N) (defects N Q) (exp (-50*x)) := by
  have h := joint_strong hx hf hc i j
  refine ⟨h.inside,h.integrable,?_⟩
  intro W hW
  refine (h.estimate W hW).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (by linarith)) W.card) (by norm_num)

end
end Paper.ShellJoint
