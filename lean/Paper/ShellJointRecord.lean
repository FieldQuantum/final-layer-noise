import Paper.ShellJointRecordMoment
import Paper.ShellTransferGroup

/-!
# The one-copy estimate at the explicit depth

The physical partition has K = 140ℓ cells per block and ℓ = ceil(12d/5).
Combining the stopping lemma and the single-record price with the common
cut yields the required estimate uniformly over the measured subsystem.
-/
set_option autoImplicit false
namespace Paper.ShellJoint
open Finset Real FinalLayer Paper.Circuit Paper.DepthGeometry Paper.DepthProof
open Paper.LocalGeometry Paper.ShellCut Paper.ShellTransfer
noncomputable section

variable {L d : ℕ} {P : Tiling L d} {σ : ℕ → Fin 4}

theorem shell_dimensions (hd : 550 ≤ d) :
    (cells d:ℝ) ≤ 140*1321*scale d ∧ 1320*scale d ≤ (ell d:ℝ) := by
  have h₁ : (12:ℝ)*d ≤ 5*ell d := by exact_mod_cast (ell_bounds d).1
  have h₂ : (5:ℝ)*ell d < 12*d+5 := by exact_mod_cast (ell_bounds d).2
  have hx := scale_ge hd
  unfold cells
  push_cast
  unfold scale at *
  constructor <;> linarith

theorem oneCopy_of_stop_price (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hst : ∀ v ∈ grid (blocks L d), ∀ X, ∃ j, First P d v X j)
    (hp : RecordPrice σ P d) : OneCopyEstimate σ P := by
  have hℓ : 0 < ell d := lt_of_lt_of_le (by decide) (ell_lower hd)
  have hK : 0 < cells d := lt_trans (by decide) (cells_lower hd)
  obtain ⟨hk,hl⟩ := shell_dimensions hd
  intro M
  exact oneCopy_of_records (table_flipLaw σ L d M) (fun x => in_grid x.val)
    hℓ hK (scale_ge hd) hk hl hst (moment_of_price hσ hd (ell_bounds d).1 hK hp M)

end
end Paper.ShellJoint
