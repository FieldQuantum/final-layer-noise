import Paper.GroupAssemblyShell
import Paper.CyclePrecisionResult

/-!
# Explicit-depth reduction for the rounded, counted sampler

Under the one-copy estimate the two algorithm constants are uniform
over matching order and phase. The circuit average is over the exact
special-unitary gates for that order.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Real
open Paper.DepthGeometry (Cyclic)
open Paper.OracleInput (width_constant)
open Paper.GroupAssembly (ShellInput uniform_scale_of_oneCopy)

theorem uniform_of_shell {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), ∀ {σ : ℕ → Fin 4},
      Cyclic σ → ShellInput σ d → Simulation σ d K Z := by
  obtain ⟨C,c,hC,hc,H⟩ := uniform_scale_of_oneCopy hd
  obtain ⟨K,hk,hK⟩ := width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hz
  exact ⟨K,Z,fun {_} hσ h => simulation_with_constants (H hσ h) hK hk hZ hz⟩

end Paper.CyclePrecision
