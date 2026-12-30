import Paper.DepthCountPaths

/-!
# The three contour costs in SM S11

The loop sum is indexed by half-length, so its root factor is 1/n.
The arc sum takes the larger count over the two frames and parities.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk

abbrev Scheduled (c : ℕ) : Prop := c ∈ ([867,954,1040,1127,1214,1300] : List ℕ)

noncomputable def theta (c : ℕ) : ℝ := (c : ℝ) / 1000

noncomputable def ratio (c : ℕ) : ℝ := 214/100 * Real.exp (-theta c)

noncomputable def c0 (c : ℕ) : ℝ :=
  (∑ i ∈ Finset.range 52, (loopCount c (2*(i+1)) : ℝ) / (i+1) *
    Real.exp (-theta c)^(2*(i+1))) + ratio c ^ 106 / (53 * (1 - ratio c ^ 2))

noncomputable def c1 (c : ℕ) : ℝ :=
  (∑ i ∈ Finset.range 56, (maxArcCount c (i+1) : ℝ) * Real.exp (-theta c)^(i+1)) +
    ratio c ^ 57 / (2 * (1 - ratio c))

noncomputable def c2 (c : ℕ) : ℝ :=
  ratio c / (1 - ratio c)^2 + ratio c / (1 - ratio c)

theorem ratio_pos (c : ℕ) : 0 < ratio c := by unfold ratio; positivity

theorem code_ge {c : ℕ} (hc : Scheduled c) : 867 ≤ c := by
  simp [Scheduled] at hc
  omega

theorem ratio_lt_one {c : ℕ} (hc : Scheduled c) : ratio c < 1 := by
  have ht : 867/1000 ≤ theta c := by
    unfold theta
    have h : (867 : ℝ) ≤ c := by exact_mod_cast code_ge hc
    linarith only [h]
  have hh := exp_neg_lt_cert (x := 867/1000) (q := 421/1000) (by decide +kernel)
  push_cast at hh
  have hi := (Real.exp_le_exp.mpr (neg_le_neg ht)).trans_lt hh
  unfold ratio
  linarith only [hi]

end Paper.DepthCount.Walk
