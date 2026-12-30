import Paper.ShellTransferCount

/-!
# Physical union multipliers and finite exceptions in S11

The determinant identity holds for every multiplier that equals one
on a joining component. All gates and exterior Walsh signs are fixed
while this identity is applied.
-/

set_option autoImplicit false
namespace Paper.DepthProof
open Finset Paper.Circuit Paper.ShellCut Paper.ShellTransfer
open FinalLayer hiding active
noncomputable section

variable {L d : ℕ} {S : Finset (Site L)}

/-- The component sign cancellation, including arbitrary union-dependent
multipliers as in the first paragraph of the transfer argument. -/
theorem exchange_sites (σ : ℕ → Fin 4) (u : Outcome σ d S) (i j : ↥S)
    (g : Finset ↥S → ℝ)
    (hg : ∀ U, j ∈ U → i ∈ U →
      linked (fun a b : ↥S => nearSite d a.val b.val) U j i → g U = 1) :
    signedSum (table σ L d S u) i j g = signedSum (table σ L d S u) i j (fun _ => 1) := by
  let E (a b : ↥S) := nearSite d a.val b.val
  refine component_exchange _ _ _ _ (fun U => piece E U j) ?_
  intro U h
  refine ⟨?_,piece_self,site_splits (E := E) (factor_signed σ u) j U⟩
  intro hi
  obtain ⟨hiU,hji⟩ := piece_mem.mp hi
  have hjU : j ∈ U :=
    (hji (fun a => a ∈ U) fun _ ha _ hb _ => iff_of_true ha hb).mpr hiU
  exact h (hg U hjU hiU hji)

/-- Relative side boundary on the physical grid, in both directions. -/
theorem shell_boundary {I : Type*} [DecidableEq I]
    (N : ℕ) (Q : Point → ℕ → Finset I) (U : Finset I) (v : Point) :
    v ∈ defects N Q U ↔ v ∈ active N Q U ∧
      ∃ w ∈ grid N \ active N Q U, side v w := by
  simp only [defects,mem_filter,mem_sdiff]
  constructor
  · rintro ⟨hv,w,hw,hs,hn⟩
    exact ⟨hv,w,⟨hw,hn⟩,hs⟩
  · rintro ⟨hv,w,⟨hw,hn⟩,hs⟩
    exact ⟨hv,w,hw,hs,hn⟩

/-- Only finitely many sizes at a fixed depth violate the partition or
band-width conditions. Each size at or above the maximum is admissible. -/
theorem excluded_tilings (hd : 550 ≤ d) :
    {L : ℕ | blocks L d < 3*(ell d+1) ∨ L < 12*groupSide d}.Finite := by
  let A := 3*cells d*(ell d+1)*(ell d+1)
  have h := Set.finite_Iio (max A (12*groupSide d))
  refine h.subset ?_
  intro L hL
  change L < max A (12*groupSide d)
  change blocks L d < 3*(ell d+1) ∨ L < 12*groupSide d at hL
  by_contra hbad
  obtain ⟨ha,hw⟩ := max_le_iff.mp (le_of_not_gt hbad)
  exact hL.elim (not_lt.mpr (enough_blocks hd ha)) (not_lt.mpr hw)

end
end Paper.DepthProof
