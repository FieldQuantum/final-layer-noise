import Paper.ContourPressureScale

/-!
# The two geometric tails and the cost of exceptional arcs

All bounds are for arbitrary finite cutoffs. The turn estimate telescopes
a linear polynomial times a geometric sequence, so no limiting exchange
is needed.
-/

set_option autoImplicit false

namespace Paper.ContourPressure
open Finset Real Paper.DepthCount.Walk
noncomputable section

theorem geometric_tail {r D : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hD : 0 < D)
    (m gap n : ℕ) (hg : gap ≠ 0) :
    (∑ k ∈ range n, r^(m + gap*k) / D) ≤ r^m / (D * (1 - r^gap)) := by
  have hgap := sub_pos.mpr (pow_lt_one₀ hr hr' hg)
  have hg' : (∑ k ∈ range n, (r^gap)^k) ≤ 1 / (1 - r^gap) := by
    apply (le_div_iff₀ hgap).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  simp_rw [pow_add, pow_mul, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ r^m)) hD.le).trans_eq ?_
  rw [mul_inv_rev]
  ring

private def rest (r : ℝ) (n : ℕ) : ℝ :=
  r^(n+1) * ((1 + (n : ℝ)) / (1-r) + 1 / (1-r)^2)

private theorem rest_step {r : ℝ} (hr : r < 1) (n : ℕ) :
    (1 + ((n+1 : ℕ) : ℝ)) * r^(n+1) + rest r (n+1) = rest r n := by
  have hd := sub_pos.mpr hr
  unfold rest
  rw [pow_succ r (n+1)]
  push_cast
  field_simp
  ring

theorem turn_tail {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) :
    (∑ k ∈ range n, (1 + ((k+1 : ℕ) : ℝ)) * r^(k+1)) ≤
      r / (1-r)^2 + r / (1-r) := by
  have he : (∑ k ∈ range n, (1 + ((k+1 : ℕ) : ℝ)) * r^(k+1)) + rest r n =
      rest r 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_assoc, rest_step hr', ih]
  have hd := sub_pos.mpr hr'
  have hrest : 0 ≤ rest r n := by unfold rest; positivity
  refine (le_add_of_nonneg_right hrest).trans_eq (he.trans ?_)
  unfold rest
  push_cast
  ring

end
end Paper.ContourPressure
