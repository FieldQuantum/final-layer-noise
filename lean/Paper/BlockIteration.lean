import Paper.BandClosure
import Paper.SingleSiteConcrete

/-!
# Iterating the one-site comparison in S4

The permanent count `u` is supplied by the untouched future rows and columns.
For each additional whole-block deletion the count rises by one. The grid
`symBlockErr` averages over disjoint sets of single and whole deletions. Its
top entry averages one independent uniform representative per selected block.
The scalar bound `envelope` depends only on the two counts, so it can be
used without conditioning the sampler on a particular pattern of flags.
-/

set_option autoImplicit false

namespace Paper.BlockIteration
open Finset FinalLayer BandAudit Paper.BandClosure Paper.Circuit Paper.SingleSiteConcrete
noncomputable section

variable {P : Parameters} {W : ℝ} {u L d M m : ℕ}

/-- The value obtained by using equality in each whole-block and single-loss estimate. -/
def envelope (P : Parameters) (W : ℝ) : ℕ → ℕ → ℝ
  | 0, u => P.B * (W + P.v ^ u)
  | j+1, u => (1-P.η) * envelope P W j u + P.η/P.r * envelope P W j (u+1)

theorem envelope_tree (P : Parameters) (W : ℝ) (m u : ℕ) :
    LossTree P.B W P.v P.η P.r m u (envelope P W m u) := by
  induction m generalizing u with
  | zero => exact LossTree.whole le_rfl
  | succ j ih => exact LossTree.erase (ih u) (ih (u+1)) le_rfl

theorem tree_le_envelope {x : ℝ} (h : LossTree P.B W P.v P.η P.r m u x) :
    x ≤ envelope P W m u := by
  induction h with
  | whole h => exact h
  | erase _ _ h ih₀ ih₁ =>
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left ih₀ (sub_nonneg.mpr P.mix_le))
      (mul_le_mul_of_nonneg_left ih₁ (div_nonneg P.mix.le
        ((P.discount.trans P.discount_le).trans P.gap.le))))

theorem envelope_nonneg (P : Parameters) (hW : 0 ≤ W) (m u : ℕ) :
    0 ≤ envelope P W m u := by
  induction m generalizing u with
  | zero => exact mul_nonneg P.leaf_nn (add_nonneg hW (pow_nonneg P.discount u))
  | succ j ih =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr P.mix_le) (ih u))
      (mul_nonneg (div_nonneg P.mix.le ((P.discount.trans P.discount_le).trans P.gap.le))
        (ih (u+1)))

/-- The physical leaf averages the bounds for all sets of `s` whole deletions.
The averaging factor is positive also for the empty family of selected blocks. -/
theorem whole_average (B Y : Finset (Site L)) {i : Site L}
    (blk : Fin m → Finset (Site L))
    (hleaf : ∀ C : Finset (Fin m), meanResidual L d B (Y \ C.biUnion blk) i ≤
      P.B * (W + P.v ^ (u+C.card))) {s : ℕ} (hs : s ≤ m) :
    symBlockErr L d B Y i blk 0 s ≤ P.B * (W + P.v ^ (u+s)) := by
  rw [symBlockErr_zero_single L d B Y i blk hs]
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
theorem physical_tree_of_step
    (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hstep : ∀ x y z, SingleData M x y z → x ≤ (1-P.η)*y + P.η/P.r*z)
    (B Y : Finset (Site L)) {i : Site L} (blk : Fin m → Finset (Site L))
    (hYB : Disjoint Y B) (hiY : i ∉ Y)
    (hsub : ∀ k, blk k ⊆ Y)
    (hpw : ∀ k l, k ≠ l → Disjoint (blk k) (blk l))
    (hpos : ∀ k, 0 < (blk k).card) (hM : ∀ k, (blk k).card ≤ M)
    (hleaf : ∀ C : Finset (Fin m), meanResidual L d B (Y \ C.biUnion blk) i ≤
      P.B * (W + P.v ^ (u+C.card)))
    {j s : ℕ} (hjs : j+s ≤ m) :
    LossTree P.B W P.v P.η P.r j (u+s) (symBlockErr L d B Y i blk j s) := by
  induction j generalizing s with
  | zero =>
    exact LossTree.whole (whole_average B Y blk hleaf (by omega))
  | succ j ih =>
    refine LossTree.erase (ih (s := s) (by omega)) (ih (s := s+1) (by omega)) ?_
    exact hstep _ _ _ (symBlockErr_singleData hL hd B Y blk hYB hiY hsub hpw hpos hM hjs)

/-- No choice of representatives occurs in this upper bound. -/
theorem symBlockErr_le_of_step
    (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hstep : ∀ x y z, SingleData M x y z → x ≤ (1-P.η)*y + P.η/P.r*z)
    (B Y : Finset (Site L)) {i : Site L} (blk : Fin m → Finset (Site L))
    (hYB : Disjoint Y B) (hiY : i ∉ Y)
    (hsub : ∀ k, blk k ⊆ Y)
    (hpw : ∀ k l, k ≠ l → Disjoint (blk k) (blk l))
    (hpos : ∀ k, 0 < (blk k).card) (hM : ∀ k, (blk k).card ≤ M)
    (hleaf : ∀ C : Finset (Fin m), meanResidual L d B (Y \ C.biUnion blk) i ≤
      P.B * (W + P.v ^ (u+C.card))) :
    symBlockErr L d B Y i blk m 0 ≤ envelope P W m u :=
  tree_le_envelope (physical_tree_of_step hL hd hstep B Y blk hYB hiY hsub hpw hpos hM hleaf
    (j := m) (s := 0) le_rfl)

/-- The geometric bound on block sizes supplies one common comparison constant. -/
theorem physical_tree
    (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hu : ∀ k : ℕ, 0 < k → k ≤ M → P.η ≤ lossRate k P.r)
    (B Y : Finset (Site L)) {i : Site L} (blk : Fin m → Finset (Site L))
    (hYB : Disjoint Y B) (hiY : i ∉ Y)
    (hsub : ∀ k, blk k ⊆ Y)
    (hpw : ∀ k l, k ≠ l → Disjoint (blk k) (blk l))
    (hpos : ∀ k, 0 < (blk k).card) (hM : ∀ k, (blk k).card ≤ M)
    (hleaf : ∀ C : Finset (Fin m), meanResidual L d B (Y \ C.biUnion blk) i ≤
      P.B * (W + P.v ^ (u+C.card))) :
    LossTree P.B W P.v P.η P.r m u (symBlockErr L d B Y i blk m 0) := by
  have hr := (P.discount.trans P.discount_le).trans_lt P.gap
  exact physical_tree_of_step hL hd (fun _ _ _ => single_data hr P.strict P.mix.le hu)
    B Y blk hYB hiY hsub hpw hpos hM hleaf (j := m) (s := 0) le_rfl

/-- A bound uniform over all chosen families and all fixed exterior masks. -/
theorem symBlockErr_le
    (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hu : ∀ k : ℕ, 0 < k → k ≤ M → P.η ≤ lossRate k P.r)
    (B Y : Finset (Site L)) {i : Site L} (blk : Fin m → Finset (Site L))
    (hYB : Disjoint Y B) (hiY : i ∉ Y)
    (hsub : ∀ k, blk k ⊆ Y)
    (hpw : ∀ k l, k ≠ l → Disjoint (blk k) (blk l))
    (hpos : ∀ k, 0 < (blk k).card) (hM : ∀ k, (blk k).card ≤ M)
    (hleaf : ∀ C : Finset (Fin m), meanResidual L d B (Y \ C.biUnion blk) i ≤
      P.B * (W + P.v ^ (u+C.card))) :
    symBlockErr L d B Y i blk m 0 ≤ envelope P W m u :=
  tree_le_envelope (physical_tree hL hd hu B Y blk hYB hiY hsub hpw hpos hM hleaf)

end
end Paper.BlockIteration
