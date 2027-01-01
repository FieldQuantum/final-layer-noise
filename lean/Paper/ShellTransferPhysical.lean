import Paper.DepthProofThreshold
import Paper.ShellTransferSharp

/-!
# Physical two-point bounds at the logarithmic shell rate

The two families can overlap and can use either axis independently. We
select one by cardinality before applying the estimate. The same tiling
works throughout the reveal process, for every pair of sites and every
conditioning set.
-/
set_option autoImplicit false

namespace Paper.ShellTransfer
open Finset Real FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {L d : ℕ} {σ : ℕ → Fin 4}

theorem sharp_cyclic (hσ : Cyclic σ) (hd : 550 ≤ d) (hN : 3 ≤ blocks L d)
    (P : Tiling L d) (hfinal : NoSplit P (σ (d-1))) :
    GroupCost.SharpPairEstimate σ (asPartition hd P) d (beta (DepthProof.scale d)) :=
  sharpPairEstimate σ hd P (DepthProof.joint_shells hσ hd hN P hfinal)

theorem sharp_pairs_exist (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hL : 3*cells d*(ell d+1)*(ell d+1) ≤ L) :
    ∃ P : Tiling L d, NoSplit P (σ (d-1)) ∧
      GroupCost.SharpPairEstimate σ (asPartition hd P) d (beta (DepthProof.scale d)) := by
  have hN := enough_blocks hd hL
  obtain ⟨P,hP⟩ := partition_exists hd hN (σ (d-1))
  exact ⟨P,hP,sharp_cyclic hσ hd (by omega) P hP⟩

/-- Absolute conditional spin covariance and bit increment under the actual
special-unitary circuit law in any fixed product measurement bases. -/
theorem sharp_absolute_pair (hσ : Cyclic σ) (hd : 550 ≤ d) (hN : 3 ≤ blocks L d)
    (P : Tiling L d) (hfinal : NoSplit P (σ (d-1)))
    (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (A B : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F)
    (ha : A ⊆ grid (groups L d)) (hb : B ⊆ grid (groups L d))
    (hu : unread (groupOf P) (insert i (insert j F)) A)
    (hv : unread (groupOf P) (insert i (insert j F)) B)
    (hs : separate A) (ht : separate B) :
    let z := √(2*exp (-50*DepthProof.scale d))
    let β := |log z|/12
    let R := blockGap (groupOf P i) (groupOf P j)
    let m := max A.card B.card
    let H := exp 1 * ((groups L d:ℝ)^2 * exp (-(R:ℝ)) + exp (-β * (m:ℝ)))
    specialCov σ L d W F i j ≤ 144 * H ∧
    specialDelta σ L d W F i j ≤ 72 * H := by
  intro z β R m H
  have hex : ∃ C : Labels, C.card = m ∧ C ⊆ grid (groups L d) ∧
      unread (groupOf P) (insert i (insert j F)) C ∧ separate C := by
    rcases max_choice A.card B.card with h | h
    · exact ⟨A,h.symm,ha,hu,hs⟩
    · exact ⟨B,h.symm,hb,hv,ht⟩
  obtain ⟨C,hc,hg,huC,hsep⟩ := hex
  have hβ : beta (DepthProof.scale d) = β := by
    rw [beta_eq (DepthProof.scale_ge hd),weight_eq]
  have hspin : specialCov σ L d W F i j ≤ 144 * H := by
    rw [(specialCov_transfer hσ (size_of_endpoints hij) (by omega) W hj i).2,
      GroupCost.meanResidual_singleton_eq_pairMean hij hi hj]
    let S := insert i (insert j F)
    let a : ↥S := ⟨i,mem_insert_self _ _⟩
    let b : ↥S := ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
    have hp := sharp_cyclic hσ hd hN P hfinal S a b
    simp only [blockOf_eq_groupOf] at hp
    have h := hp R (blockGap_span _ _) C hg ((unread_iff _ _ _).mp huC)
    unfold H
    rw [← mul_assoc,← hβ,← hc]
    rcases hsep with hsep | hsep
    · exact h Prod.fst (Or.inl rfl) hsep
    · exact h Prod.snd (Or.inr rfl) hsep
  exact ⟨hspin, by rw [specialCov_eq_delta] at hspin; linarith⟩

end
end Paper.ShellTransfer
