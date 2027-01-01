import Paper.ShellTransferOrder

/-!
# Retaining the full unread-group rate through the pair criterion

The exponent in the grouped band proof may be taken to be the logarithmic
shell rate. Monotonicity also gives every smaller rate for the same
physical partition and schedule.
-/
set_option autoImplicit false

namespace Paper.GroupCost
open Finset Real FinalLayer Paper.Circuit Paper.GroupOrder
noncomputable section

variable {L N D d : ℕ} {β β' : ℝ} {σ : ℕ → Fin 4} {G : Partition L N D}

def SharpPairEstimate (σ : ℕ → Fin 4) (P : Partition L N D) (d : ℕ) (β : ℝ) : Prop :=
  ∀ (S : Finset (Site L)) (i j : ↥S) (R : ℕ),
    spanAtLeast (blockOf P i.val) (blockOf P j.val) R →
    ∀ A : Labels, A ⊆ grid N → (∀ a ∈ S, blockOf P a ∉ A) →
    ∀ coord : Point → ℕ, (coord = Prod.fst ∨ coord = Prod.snd) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → coord a ≠ coord b) →
    pairMean (ShellCut.flipMeasure σ L d S)
      (fun u => ShellCut.marginal σ L d S u.1) Prod.snd i j ≤
      144 * exp 1 * ((N:ℝ)^2 * exp (-(R:ℝ)) + exp (-β * (A.card:ℝ)))

theorem SharpPairEstimate.weaken (h : SharpPairEstimate σ G d β) (hb : β' ≤ β) :
    SharpPairEstimate σ G d β' := by
  intro S i j R hs A hA hu c hc hsplit
  exact (h S i j R hs A hA hu c hc hsplit).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hb) (Nat.cast_nonneg _)))) (by positivity))

theorem sharp_one : SharpPairEstimate σ G d 1 ↔ PairEstimate σ G d := by
  simp only [SharpPairEstimate,PairEstimate,neg_mul,one_mul]

theorem SharpPairEstimate.standard (h : SharpPairEstimate σ G d β) (hb : 1 ≤ β) :
    PairEstimate σ G d := sharp_one.mp (h.weaken hb)

end
end Paper.GroupCost

namespace Paper.ShellTransfer
open Finset Real FinalLayer Paper.Circuit Paper.DepthProof
noncomputable section

variable {L d : ℕ}

theorem sharpPairEstimate (σ : ℕ → Fin 4) (hd : 550 ≤ d) (P : Tiling L d)
    (J : JointEstimate σ P) :
    GroupCost.SharpPairEstimate σ (asPartition hd P) d (beta (scale d)) := by
  intro S i j R hs A hA hu c hc hsplit
  rw [blockOf_eq_groupOf,blockOf_eq_groupOf] at hs
  simp only [blockOf_eq_groupOf] at hu
  have hempty (b : Bool) : Unread (groups L d) (cells d) (measuredCell P S) b ∅ :=
    ⟨empty_subset _,by simp,by simp⟩
  have hfull (b : Bool) (he : c = coord b) :
      Unread (groups L d) (cells d) (measuredCell P S) b A := by
    refine ⟨hA,?_,fun a => hu a.val a.property⟩
    rw [← he]
    intro p hp q hq heq
    by_contra hne
    exact hsplit p hp q hq hne heq
  rcases hc with hc | hc
  · simpa only [card_empty,Nat.max_zero] using
      pair_of_joint σ hd P S i j (J S i j) hs (hfull true hc) (hempty false)
  · simpa only [card_empty,Nat.zero_max] using
      pair_of_joint σ hd P S i j (J S i j) hs (hempty true) (hfull false hc)

theorem sharpPairEstimate_of_oneCopy (σ : ℕ → Fin 4) (hd : 550 ≤ d) (P : Tiling L d)
    (hone : OneCopyEstimate σ P) :
    GroupCost.SharpPairEstimate σ (asPartition hd P) d (beta (scale d)) :=
  sharpPairEstimate σ hd P (joint_of_oneCopy σ hd P hone)

end
end Paper.ShellTransfer
