import Paper.ShellTransferGroup
import Paper.GroupCostCriterion

/-!
# Passing from cell coordinates to the group order

Grouping first in blocks and then in triples gives exactly the partition
used in the chain rule. In particular, this conversion leaves the physical
site set and the measured marginal unchanged.
-/

set_option autoImplicit false

namespace Paper.ShellTransfer
open Paper.Circuit
noncomputable section

variable {L d : ℕ}

def asPartition (hd : 550 ≤ d) (P : Tiling L d) :
    GroupOrder.Partition L (groups L d) (groupSide d) :=
  GroupOrder.ofCells (N := groups L d) (K := 3 * cells d) P
    (show blocks L d * cells d = groups L d * (3 * cells d) by unfold blocks; ring)
    (Nat.mul_pos (by decide) (lt_trans (by decide) (cells_lower hd)))
    (lt_of_lt_of_le (by decide) (ell_lower hd))

theorem blockOf_eq_groupOf (hd : 550 ≤ d) (P : Tiling L d) (i : Site L) :
    GroupOrder.blockOf (asPartition hd P) i = groupOf P i := by
  simp only [GroupOrder.blockOf, asPartition, GroupOrder.ofCells, groupOf, parent, siteCell,
    point, DepthGeometry.Partition.cell, Nat.div_div_eq_div_mul, Nat.mul_comm (cells d) 3]

theorem pairEstimate (σ : ℕ → Fin 4) (hd : 550 ≤ d) (P : Tiling L d)
    (J : JointEstimate σ P) : GroupCost.PairEstimate σ (asPartition hd P) d := by
  intro S i j R hs A hA hu c hc hsplit
  rw [blockOf_eq_groupOf, blockOf_eq_groupOf] at hs
  simp only [blockOf_eq_groupOf] at hu
  exact group_estimate σ hd P J S i j R hs A hA hu c hc hsplit

theorem pairEstimate_of_oneCopy (σ : ℕ → Fin 4) (hd : 550 ≤ d) (P : Tiling L d)
    (hone : OneCopyEstimate σ P) : GroupCost.PairEstimate σ (asPartition hd P) d :=
  pairEstimate σ hd P (joint_of_oneCopy σ hd P hone)

theorem enough_blocks (hd : 550 ≤ d) (hL : 3*cells d*(ell d+1)*(ell d+1) ≤ L) :
    3*(ell d+1) ≤ blocks L d := by
  apply Nat.mul_le_mul_left
  refine (Nat.le_div_iff_mul_le ?_).mpr ?_
  · have := cells_lower hd
    positivity
  · rw [Nat.mul_comm]
    exact hL

theorem exists_pairEstimate (σ : ℕ → Fin 4) (hd : 550 ≤ d)
    (hL : 3*cells d*(ell d+1)*(ell d+1) ≤ L)
    (hone : ∀ P : Tiling L d, NoSplit P (σ (d-1)) → OneCopyEstimate σ P) :
    ∃ P : Tiling L d, NoSplit P (σ (d-1)) ∧ GroupCost.PairEstimate σ (asPartition hd P) d := by
  obtain ⟨P,hP⟩ := partition_exists hd (enough_blocks hd hL) (σ (d-1))
  exact ⟨P,hP,pairEstimate_of_oneCopy σ hd P (hone P hP)⟩

end
end Paper.ShellTransfer
