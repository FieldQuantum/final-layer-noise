import Paper.RouteSignedCost
import Paper.ShellTransferSharp

/-!
# From one-copy shell estimates to the grouped pair criterion in SM S11

The static signed sum is charged only on tuples that do not designate
another prescribed active center as inactive. We use the exact product
of the remaining local counts before applying the uniform degree bound.
-/
set_option autoImplicit false
namespace Paper.LiteralSigned
open Finset Real FinalLayer Paper.DepthProof Paper.ShellJoint Paper.RouteSigned
open Paper.ShellTransfer Paper.ShellCut
noncomputable section

/-- Each factor uses the number of neighbors outside W. A zero factor
removes the entire contribution. -/
def available (N : ℕ) (W : Finset Point) : ℕ :=
  ∏ v ∈ W, (2^(neighbors N v \ W).card - 1)

/-- The count of first misses depends on the merged set of each tuple.
The estimate retains the exact number of conflict-free neighbor tuples. -/
theorem conflict_budget (x : ℝ) (N : ℕ) (W : Finset Point) :
    ((branches N W).card : ℝ) * branchBudget x W.card ≤
      (available N W : ℝ) * missBudget x W.card := by
  have h : (branches N W).card ≤ available N W * 6000^(4*W.card) := by
    rw [branches_card]
    refine (sum_le_sum (g := fun _ => 6000^(4*W.card)) ?_).trans_eq ?_
    · exact fun _ hf => Nat.pow_le_pow_right (by decide) (merged_le (mem_filter.mp hf).1)
    · rw [sum_const, smul_eq_mul, surviving_card]
      rfl
  have hr : ((branches N W).card : ℝ) ≤ (available N W : ℝ) * 6000^(4*W.card) := by
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hr (branchBudget_nonneg x W.card)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (first_count x le_rfl) (Nat.cast_nonneg _)

theorem available_le (N : ℕ) (W : Finset Point) : available N W ≤ 15^W.card := by
  unfold available
  refine (prod_le_prod' (g := fun _ => 15) ?_).trans_eq (prod_const _)
  intro v _
  have h := Nat.pow_le_pow_right (by decide : 0 < 2)
    ((card_le_card (sdiff_subset (s := neighbors N v) (t := W))).trans (neighbors_card N v))
  exact Nat.sub_le_sub_right h 1

variable {L d : ℕ}

/-- The same interface as ShellTransfer.joint_of_oneCopy. All supports,
signs and both copies come from the measured Walsh table of this tiling. -/
theorem joint_of_oneCopy (σ : ℕ → Fin 4) (hd : 550 ≤ d) (P : Tiling L d)
    (hone : OneCopyEstimate σ P) : JointEstimate σ P := by
  intro S i j
  have hf := table_flipLaw σ L d S
  have hx := scale_ge hd
  refine ⟨?_,cost_integrable hf.bounded i j,?_⟩
  · intro X v hv
    simp only [DepthProof.defects, DepthProof.active, mem_filter] at hv
    exact hv.1.1
  intro W hW
  refine ((counted_cost hx hf (hone S) i j hW).trans
    (conflict_budget (scale d) (blocks L d) W)).trans ?_
  have hc : (available (blocks L d) W : ℝ) ≤ 15^W.card := by
    exact_mod_cast available_le (blocks L d) W
  refine (mul_le_mul_of_nonneg_right hc (missBudget_nonneg _ _)).trans ?_
  rw [neighbor_count, total, exponent]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (by linarith only [hx])) W.card) (by norm_num)

/-- The sharp unread-group rate, for both row and column separations on
the same cell partition supplied with the one-copy hypothesis. -/
theorem sharpPairEstimate_of_oneCopy (σ : ℕ → Fin 4) (hd : 550 ≤ d) (P : Tiling L d)
    (hone : OneCopyEstimate σ P) :
    GroupCost.SharpPairEstimate σ (asPartition hd P) d (beta (DepthProof.scale d)) :=
  sharpPairEstimate σ hd P (Paper.LiteralSigned.joint_of_oneCopy σ hd P hone)

end
end Paper.LiteralSigned
