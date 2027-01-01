import Paper.ReviewIterateOnline

/-!
# SM S10. Ports at a vertical cut of the doubled tensor network

Every gate crossing the cut has one endpoint in the right column.
A port identifies that endpoint by layer and row. At that endpoint
the gate reads one incoming and one outgoing ket-bra pair.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Ports
open Finset Paper.TensorChain
open scoped Classical
noncomputable section
variable {L d : ℕ}

/-- Right-hand rows of gates between columns c and c+1, with their
original time stamps, in either order of the two endpoints. -/
def slots (ls : Exact.Physical L d) (c : ℕ) : Finset (Fin d × Fin L) :=
  univ.filter fun p => ∃ g ∈ ls p.1,
    (g.1.2.val = c ∧ g.2.1.2.val = c+1 ∧ g.2.1.1 = p.2) ∨
    (g.2.1.2.val = c ∧ g.1.2.val = c+1 ∧ g.1.1 = p.2)

theorem empty (ls : Exact.Physical L d) {c : ℕ} (hc : L ≤ c+1) : slots ls c = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨_,g,_,hg⟩ := mem_filter.mp hp
  rcases hg with ha|ha <;> omega

end
end Paper.ReviewIterate.Ports
