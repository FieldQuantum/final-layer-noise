import Paper.BlockIteration
import Paper.BlockDeletion

/-!
# S4, comparison with independent representatives

The same conditioning record is used for the entire argument. Initial
deletions may be arbitrary away from the selected blocks. Even further
losses, possibly depending on the representatives, only decrease the cost.
-/

set_option autoImplicit false

namespace Paper.BlockIteration
open Finset Real FinalLayer BandAudit Paper.BandClosure Paper.Circuit Paper.SingleSiteConcrete
noncomputable section

variable {P : Parameters} {u L d M m w : ℕ}

abbrev Picks (blk : Fin m → Finset (Site L)) := ∀ k : Fin m, ↥(blk k)

def selected {blk : Fin m → Finset (Site L)} (rep : Picks blk) : Finset (Site L) :=
  univ.image fun k => (rep k).val

/-- Counting all independent choices gives the product of the block sizes. -/
theorem card_picks (blk : Fin m → Finset (Site L)) :
    Fintype.card (Picks blk) = ∏ k, (blk k).card := by
  simp only [Picks, Fintype.card_pi, Fintype.card_coe]

/-- Equality with the normalized counting average, including `m = 0`. -/
theorem uniform_picks (L d : ℕ) (B Y : Finset (Site L)) (i : Site L)
    (blk : Fin m → Finset (Site L)) :
    (∑ rep : Picks blk, meanResidual L d B (Y \ selected rep) i) / Fintype.card (Picks blk) =
      symBlockErr L d B Y i blk m 0 := by
  rw [symBlockErr_full_single, card_picks, Nat.cast_prod]
  unfold blockConfigErr
  let e : Picks blk ≃ (∀ a : ↥(univ : Finset (Fin m)), ↥(blk a.val)) :=
    { toFun := fun x a => x a.val
      invFun := fun x k => x ⟨k,mem_univ k⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  dsimp only
  rw [← Equiv.sum_comp e]
  refine congrArg (fun x : ℝ => x / ∏ k, ((blk k).card : ℝ)) ?_
  refine sum_congr rfl fun rep _ => ?_
  rw [biUnion_empty, empty_union]
  have h : selected rep =
      univ.image (fun a : ↥(univ : Finset (Fin m)) => (e rep a).val) := by
    ext v
    simp only [selected, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨k,h⟩ => ⟨⟨k, mem_univ k⟩, h⟩, fun ⟨k,h⟩ => ⟨k.val,h⟩⟩
  rw [h]

/-- At each choice, any further losses are marginalized before the absolute value. -/
theorem more_losses_le (L d : ℕ) (B Y E : Finset (Site L)) (i : Site L)
    (blk : Fin m → Finset (Site L)) (loss : Picks blk → Finset (Site L))
    (h : ∀ rep, E ∪ selected rep ⊆ loss rep) :
    (∑ rep : Picks blk, meanResidual L d B (Y \ loss rep) i) / Fintype.card (Picks blk) ≤
      symBlockErr L d B (Y \ E) i blk m 0 := by
  rw [← uniform_picks]
  refine div_le_div_of_nonneg_right (sum_le_sum fun rep _ => ?_) (Nat.cast_nonneg _)
  have he : (Y \ E) \ selected rep = Y \ (E ∪ selected rep) := by
    ext v
    simp only [mem_sdiff, mem_union]
    tauto
  rw [he]
  exact meanResidual_mono_del B Y i (h rep)

/-- The manuscript's induction estimate for `m` independent single losses and
`u` permanent row and column witnesses, with an arbitrary prior deletion `E`.
The hypothesis at each leaf concerns the actual deterministic whole deletion. -/
theorem compare_picks
    (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hu : ∀ k : ℕ, 0 < k → k ≤ M → P.η ≤ lossRate k P.r)
    (B Y E : Finset (Site L)) {i : Site L} (blk : Fin m → Finset (Site L))
    (hYB : Disjoint Y B) (hiY : i ∉ Y)
    (hsub : ∀ k, blk k ⊆ Y \ E)
    (hpw : ∀ k l, k ≠ l → Disjoint (blk k) (blk l))
    (hpos : ∀ k, 0 < (blk k).card) (hM : ∀ k, (blk k).card ≤ M)
    (hleaf : ∀ C : Finset (Fin m), meanResidual L d B (Y \ (E ∪ C.biUnion blk)) i ≤
      P.B * (sites L * exp (-P.lam * w) + P.v ^ (u+C.card)))
    (hwin : sites L * exp (-P.lam/2*w) ≤ 1) (hcap : m+u ≤ w)
    (loss : Picks blk → Finset (Site L)) (hloss : ∀ rep, E ∪ selected rep ⊆ loss rep) :
    (∑ rep : Picks blk, meanResidual L d B (Y \ loss rep) i) / Fintype.card (Picks blk) ≤
      2 * P.B * (alpha P)^m * P.ξ^u ∧
    2 * P.B * (alpha P)^m * P.ξ^u ≤ 2 * P.B * (alpha P)^(m+u) := by
  have hx := (exp_pos _).trans_le P.window
  have hr := hx.trans P.gap
  have ha := contraction P.mix P.mix_le hx P.gap P.strict
  have hw := window_budget w hwin P.window
  have h := physical_tree (P := P) (W := sites L * exp (-P.lam * w)) (u := u)
    hL hd hu B (Y \ E) blk (hYB.mono_left sdiff_subset)
    (fun hi => hiY (mem_sdiff.mp hi).1) hsub hpw hpos hM (fun C => by
      have he : (Y \ E) \ C.biUnion blk = Y \ (E ∪ C.biUnion blk) := by
        ext v
        simp only [mem_sdiff, mem_union]
        tauto
      rw [he]
      exact hleaf C)
  constructor
  · exact (more_losses_le L d B Y E i blk loss hloss).trans
      (iterate_tree h P.leaf_nn P.discount P.discount_le (P.gap.trans P.strict).le
        P.mix.le P.mix_le hr hw hcap)
  · rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le ha.1 u)
      (mul_nonneg (mul_nonneg (by norm_num) P.leaf_nn) (pow_nonneg (hx.trans_le ha.1).le m))

end
end Paper.BlockIteration
