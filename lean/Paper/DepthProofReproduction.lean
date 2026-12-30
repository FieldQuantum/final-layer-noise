import Paper.DepthProofProbes
import Paper.DepthProofWalkWeights

/-!
# Exact 19-place contour inputs from the supplementary audit

Every temperature is evaluated on the full finite integer recurrence.
The product, ceiling, and upper-log rules are those of SM S11. The
independent analytic enclosure therefore uses exactly the same six
rational inputs as the displayed pair recursion.
-/

set_option autoImplicit false
namespace Paper.DepthProof.Precision
open Paper.DepthCount Paper.DepthCount.Walk Paper.DepthCount.Kernel
open Paper.DepthCount.Kernel.Cert
noncomputable section

theorem column_certificate {c : ℕ} (hc : Scheduled c) :
    column c table = (denominator:ℤ) * totalFloor c := by
  simp only [Scheduled,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem script_exact {c : ℕ} (hc : Scheduled c) :
    scriptPressure c = Paper.DepthNumbers.pressure ((c:ℚ)/1000) := by
  refine pressure_of_table hc _ blocks ?_
  rw [List.map_map]
  exact (congrArg (column c) table_certificate).trans (column_certificate hc)

theorem finite_exact {c : ℕ} (hc : Scheduled c) :
    finiteCheck c = Paper.DepthNumbers.pressure ((c:ℚ)/1000) :=
  (finiteCheck_eq c).trans (script_exact hc)

theorem finite_safe {c : ℕ} (hc : Scheduled c) :
    pressureCost c ≤ (finiteCheck c:ℝ) := by
  rw [finite_exact hc]
  exact (pressure_bounds c hc).2

theorem finite_boundary {c : ℕ} (hc : Scheduled c) :
    let w := expHi ((c:ℚ)/1000)
    let r := 214/100*w
    r < 1 ∧
    (∑ i ∈ Finset.range 56, (boundaryCount c (i+1):ℚ)*w^(i+1)) +
      arcTail r + 4*turnCost r/1320 < 310741/1000000 := by
  dsimp only
  rw [boundary_eq,weight_eq _ hc,← arcTerms_eq _ hc]
  exact ⟨(pressure_round c hc).1,(pressure_round c hc).2.1⟩

theorem finite_order :
    finiteCheck 867 < 396500000000 ∧ finiteCheck 1300 < 6984/100 ∧
    finiteCheck 1300 < finiteCheck 1214 ∧ finiteCheck 1214 < finiteCheck 1127 ∧
    finiteCheck 1127 < finiteCheck 1040 ∧ finiteCheck 1040 < finiteCheck 954 ∧
    finiteCheck 954 < finiteCheck 867 := by
  rw [finite_exact (c := 867) (by decide),finite_exact (c := 954) (by decide),
    finite_exact (c := 1040) (by decide),finite_exact (c := 1127) (by decide),
    finite_exact (c := 1214) (by decide),finite_exact (c := 1300) (by decide)]
  decide +kernel

end
end Paper.DepthProof.Precision
