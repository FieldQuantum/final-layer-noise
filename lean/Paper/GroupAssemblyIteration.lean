import Paper.BlockIteration
import Paper.CycleCircuitSym

/-!
# Deletion trees for cyclic matching schedules

The whole-group comparison is averaged over all subsets of a given size.
The one-site comparison then constructs the tree for the actual residuals,
with one common contraction for all group sizes in the allowed interval.
-/

set_option autoImplicit false
namespace Paper.GroupAssembly
open Finset FinalLayer BandAudit Paper.BandClosure Paper.Circuit
open Paper.CycleCircuit Paper.BlockIteration
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {P : Parameters} {W : ℝ} {u L d M m : ℕ} {σ : ℕ → Fin 4}

/-- The physical leaf averages the bounds for all sets of `s` whole deletions.
The averaging factor is positive also for the empty family of selected blocks. -/
theorem whole_average (B Y : Finset (Site L)) {i : Site L}
    (blk : Fin m → Finset (Site L))
    (hleaf : ∀ C : Finset (Fin m), meanResidual σ L d B (Y \ C.biUnion blk) i ≤
      P.B * (W + P.v ^ (u+C.card))) {s : ℕ} (hs : s ≤ m) :
    symBlockErr σ L d B Y i blk 0 s ≤ P.B * (W + P.v ^ (u+s)) := by
  rw [symBlockErr_zero_single σ L d B Y i blk hs]
  have hpos : (0 : ℝ) < Nat.choose m s := by exact_mod_cast Nat.choose_pos hs
  apply (div_le_iff₀ hpos).mpr
  calc
    _ ≤ ∑ _C ∈ (univ : Finset (Fin m)).powersetCard s, P.B * (W + P.v ^ (u+s)) := by
      refine sum_le_sum fun C hC => ?_
      simpa only [(mem_powersetCard.mp hC).2] using hleaf C
    _ = _ := by
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- The entire triangular grid consists of physical deletion trees.
Every step uses the single-site comparison for the actual Haar residual. -/
theorem physical_tree
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hu : ∀ k : ℕ, 0 < k → k ≤ M → P.η ≤ lossRate k P.r)
    (B Y : Finset (Site L)) {i : Site L} (blk : Fin m → Finset (Site L))
    (hYB : Disjoint Y B) (hiY : i ∉ Y)
    (hsub : ∀ k, blk k ⊆ Y)
    (hpw : ∀ k l, k ≠ l → Disjoint (blk k) (blk l))
    (hpos : ∀ k, 0 < (blk k).card) (hM : ∀ k, (blk k).card ≤ M)
    (hleaf : ∀ C : Finset (Fin m), meanResidual σ L d B (Y \ C.biUnion blk) i ≤
      P.B * (W + P.v ^ (u+C.card)))
    {j s : ℕ} (hjs : j+s ≤ m) :
    LossTree P.B W P.v P.η P.r j (u+s) (symBlockErr σ L d B Y i blk j s) := by
  induction j generalizing s with
  | zero =>
    exact LossTree.whole (whole_average B Y blk hleaf (by omega))
  | succ j ih =>
    refine LossTree.erase (ih (s := s) (by omega)) (ih (s := s+1) (by omega)) ?_
    have hr := (P.discount.trans P.discount_le).trans_lt P.gap
    exact single_data hr P.strict P.mix.le hu (symBlockErr_singleData hσ hL hd B Y blk hYB hiY hsub hpw hpos hM hjs)

/-- A bound uniform over all chosen families and all fixed exterior masks. -/
theorem symBlockErr_le
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (hu : ∀ k : ℕ, 0 < k → k ≤ M → P.η ≤ lossRate k P.r)
    (B Y : Finset (Site L)) {i : Site L} (blk : Fin m → Finset (Site L))
    (hYB : Disjoint Y B) (hiY : i ∉ Y)
    (hsub : ∀ k, blk k ⊆ Y)
    (hpw : ∀ k l, k ≠ l → Disjoint (blk k) (blk l))
    (hpos : ∀ k, 0 < (blk k).card) (hM : ∀ k, (blk k).card ≤ M)
    (hleaf : ∀ C : Finset (Fin m), meanResidual σ L d B (Y \ C.biUnion blk) i ≤
      P.B * (W + P.v ^ (u+C.card))) :
    symBlockErr σ L d B Y i blk m 0 ≤ envelope P W m u :=
  tree_le_envelope (physical_tree hσ hL hd hu B Y blk hYB hiY hsub hpw hpos hM hleaf
    (j := m) (s := 0) le_rfl)

end
end Paper.GroupAssembly
