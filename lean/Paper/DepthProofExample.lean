import Paper.DepthProofThreshold

/-!
# Realizing the depth-550 covariance bound

A concrete witness with a nonempty conditioning set. The witness uses
both far-apart endpoints and many unread groups. The first admissible
size is large because the S11 proof uses a coarse auxiliary grid.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Finset Real Paper.Circuit Paper.ShellTransfer
open Paper.CycleCircuit Paper.GroupOrder
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {σ : ℕ → Fin 4} {d L : ℕ}

theorem column_witness (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hL : 3*cells d*(ell d+1)*(ell d+1) ≤ L) :
    ∃ P : Tiling L d, NoSplit P (σ (d-1)) ∧
      ∃ i j : Site L,
        let F := firstExcept (asPartition hd P) i j
        groupOf P i = (0,0) ∧ groupOf P j = (groups L d-1,0) ∧
        i ≠ j ∧ i ∉ F ∧ j ∉ F ∧ F.Nonempty ∧
        (∀ W, specialCov σ L d W F i j ≤ exp (-(groups L d:ℝ)/2)) ∧
          exp (-(groups L d:ℝ)/2) < 1 := by
  have hn := enough_blocks hd hL
  unfold blocks at hn
  have hg : 80 ≤ groups L d := by have := ell_lower hd; omega
  obtain ⟨P,hP,hp⟩ := exists_pairEstimate σ hd hL (shellInput hσ hd L hL)
  refine ⟨P,hP,?_⟩
  simpa only [blockOf_eq_groupOf] using column_bound hσ (by omega) hg hp

/-- At exactly 550 layers each order has a tiling with 1321 group
columns. The first column is observed except for two distant endpoints. -/
theorem example550 (hσ : Cyclic σ) :
    ∃ (i j : Site 967450730400) (F : Finset (Site 967450730400)),
      i ≠ j ∧ i ∉ F ∧ j ∉ F ∧ F.Nonempty ∧
      (∀ W, specialCov σ 967450730400 550 W F i j ≤ exp (-1321/2)) ∧ exp (-1321/2) < 1 := by
  have hl : 3*cells 550*(ell 550+1)*(ell 550+1) ≤ 967450730400 := by decide +kernel
  have hg : (groups 967450730400 550 : ℝ) = 1321 := by
    rw [show groups 967450730400 550 = 1321 by decide +kernel]
    norm_num
  obtain ⟨P,_,i,j,_,_,hij,hi,hj,hF,hc,hlt⟩ := column_witness hσ (by decide) hl
  rw [hg] at hc hlt
  exact ⟨i,j,_,hij,hi,hj,hF,hc,hlt⟩

end
end Paper.DepthProof
