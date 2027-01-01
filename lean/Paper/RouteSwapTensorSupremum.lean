import Paper.RouteSwapTensorEnsemble

/-!
# The physical and transported conditional moments have the same range

A joint ensemble transports to its own density. Conversely the spectral
resolution of any positive trace-one matrix gives an ensemble on the
physical site register.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor.Transport

open Finset FinalLayer Paper.Circuit Paper.ShellCut Paper.DepthProof.Conditional
open scoped Classical ComplexOrder
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d)
  (M : Finset (Site L)) (keep : Finset ↥(C.allowed ∩ M) → Prop)

theorem range_eq :
    Set.range (mixedCost C M keep) =
      value C M keep '' {ρ | ρ.PosSemidef ∧ ρ.trace = 1} := by
  ext x
  constructor
  · rintro ⟨ρ,rfl⟩
    exact ⟨density C ρ,⟨density_pos C ρ,density_trace C ρ⟩,(mixed_transport C ρ M keep).symm⟩
  rintro ⟨D,⟨hD,ht⟩,rfl⟩
  obtain ⟨ρ,rfl⟩ := density_onto C hD ht
  exact ⟨ρ,mixed_transport C ρ M keep⟩

/-- Equality of the physical and transported suprema, including an empty
active register, unmeasured idle outputs and empty support families. -/
theorem supremum_eq :
    sSup (Set.range (mixedCost C M keep)) =
      sSup (value C M keep '' {ρ | ρ.PosSemidef ∧ ρ.trace = 1}) := by
  rw [range_eq]

theorem density_sup_eq (h : Nonempty C.Wire) :
    sSup (Set.range (mixedCost C M keep)) = sSup (C.densityRange M keep h) := by
  rw [supremum_eq,value_eq C M keep h]
  rfl

theorem value_range_nonempty :
    (value C M keep '' {ρ | ρ.PosSemidef ∧ ρ.trace = 1}).Nonempty := by
  let ψ := ketZero (Site L)
  exact ⟨_,jointDensity (vector C ψ),⟨jointDensity_pos _,
    jointDensity_trace _ ((vector_norm C ψ).trans (ketZero_normSq _))⟩,rfl⟩

end
end Paper.RouteSwapTensor.Transport
