import Paper.DepthGeometryRelease
import Paper.CycleCircuitOrder
import Paper.DepthProofWires

/-!
# The S11 wire budget for the concrete incidence cut
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.CycleCircuit Paper.DepthProof

/-- The cyclic direction counts remain valid for the backward time index
used to discount fresh wires, including all incomplete initial periods. -/
theorem wire_budget {σ : ℕ → Fin 4} {d n ℓ : ℕ} {I : Finset Incidence}
    (hσ : Cyclic σ) (hn : n < d)
    (hwidth : ∀ i ∈ I, i.hi + 1 ≤ i.lo + ℓ + 3) (V : Box) :
    WireBudget (fresh σ d V I) ℓ I.card n := by
  apply WireBudget.of_incidence I (fun i k => (step (reverseAt σ d k) i.face.normal : ℝ))
  · intro k
    unfold fresh
    positivity
  · intro i _ k
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast step_le _ _⟩
  · intro i _ t
    have hh := (reverseAt_cyclic hσ d).period t i.face.normal
    unfold remaining at hh
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at hh
    exact_mod_cast hh.le
  · intro k hk
    have hd := hk.trans_lt hn
    rw [reverseAt_eq hσ hd,show d-1-k = d-k-1 by omega]
    exact fresh_bound hσ hd hwidth V


end

end Paper.DepthGeometry
