import Paper.ShellJointRecord
import Paper.ShellJointStop
import Paper.GroupAssemblyShell

/-!
# Physical shell estimate from a uniform one-record price

All supports stop, including those that never meet the outer boundary.
The common cut and exact projection identities allow the argument to be
applied to every measured subsystem.
-/
set_option autoImplicit false
namespace Paper.ShellJoint
open Paper.DepthGeometry Paper.ShellTransfer
noncomputable section

variable {L d : ℕ} {P : Tiling L d} {σ : ℕ → Fin 4}

theorem oneCopy_of_price (hσ : Cyclic σ) (hd : 550 ≤ d) (hn : 3 ≤ blocks L d)
    (hp : RecordPrice σ P d) : OneCopyEstimate σ P :=
  oneCopy_of_stop_price hσ hd (fun _ hv => exists_first P hd rfl rfl hn hv) hp

theorem joint_of_price (hσ : Cyclic σ) (hd : 550 ≤ d) (hn : 3 ≤ blocks L d)
    (hp : RecordPrice σ P d) : JointEstimate σ P :=
  joint_of_oneCopy σ hd P (oneCopy_of_price hσ hd hn hp)

theorem shellInput_of_price (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hp : ∀ L, 3*(ell d+1) ≤ blocks L d →
      ∀ P : Tiling L d, NoSplit P (σ (d-1)) → RecordPrice σ P d) :
    GroupAssembly.ShellInput σ d := by
  intro L hL P hP
  have hn := enough_blocks hd hL
  exact oneCopy_of_price hσ hd (by omega) (hp L hn P hP)

end
end Paper.ShellJoint
