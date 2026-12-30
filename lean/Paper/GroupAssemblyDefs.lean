import Paper.CycleCircuitCost
import Paper.SharpModel

/-!
# Physical and scalar error bounds for a general circuit schedule

The parameters and rate constants are fixed before the side length,
window, and erasure rate. The full-history case has zero truncation error.
-/
set_option autoImplicit false

namespace Paper.GroupAssembly
open Finset Real Paper.CycleCircuit Paper.BandClosure
noncomputable section

def Physical (σ : ℕ → Fin 4) (P : Parameters) (d : ℕ) : Prop :=
  ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → 4*w ≤ L → 0 ≤ γ → γ ≤ 1 →
    12 * (P.D : ℝ) ≤ L → sites L * exp (-P.lam/2*w) ≤ 1 →
    Nonempty (Inputs P L w γ (retainedError σ L d w γ))

variable {σ : ℕ → Fin 4} {L d : ℕ} {C c γ ε : ℝ}

/-- The loss exponent has no prefactor depending on the lattice size. -/
structure Scale (σ : ℕ → Fin 4) (d : ℕ) (C c : ℝ) : Prop where
  large : 1 ≤ C
  pos : 0 < c
  short : ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
    retainedError σ L d w γ ≤ C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ)))

theorem scale_of_physical {P : Parameters} (h : Physical σ P d) : ∃ C c, Scale σ d C c := by
  obtain ⟨C,c,hC,hc,H⟩ := strong_S1 P
  refine ⟨C,c,hC,hc,?_⟩
  intro L w γ hL hw hγ hγ'
  have hw' : 4*w ≤ L := by omega
  simpa only [sites, sq] using H L w γ (retainedError σ L d w γ)
    ⟨hL, hw', hγ, hγ', unit_bound σ L d w hγ hγ', h L w γ hL hw' hγ hγ'⟩

theorem Scale.adaptive (h : Scale σ d C c) (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (z : ℝ) :
    retainedError σ L d (AdaptiveWindow.window L z) γ ≤
      C * (↑(L*L) * exp (-c*⌈z⌉₊) + exp (-c*(↑(L*L)*γ))) := by
  unfold AdaptiveWindow.window
  split
  · exact h.short _ _ _ hL ‹_› hγ hγ'
  · simp only [retainedError, maskError_full, mul_zero, sum_const_zero]
    have hC : 0 < C := zero_lt_one.trans_le h.large
    positivity

theorem Scale.precision (h : Scale σ d C c) (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hε : 0 < ε) (hz : log (4*C/ε)/c ≤ ↑(L*L) * γ) :
    retainedError σ L d (AdaptiveWindow.window L (log (4*C*↑(L*L)/ε)/c)) γ ≤ ε/2 := by
  have hn : (0 : ℝ) < ↑(L*L) := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  exact (h.adaptive hL hγ hγ' _).trans (BandAudit.precision hn h.pos
    (zero_lt_one.trans_le h.large) hε (Nat.le_ceil _) hz)

theorem Scale.sampling_constant (h : Scale σ d C c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      log (4*C/ε)/c ≤ K * log (2/ε) := by
  obtain ⟨K,hK,hk⟩ := SharpModel.log_constant (A := 2*C) (by linarith [h.large]) h.pos
  refine ⟨K,hK,?_⟩
  rwa [show 4*C = 2*(2*C) by ring]

end
end Paper.GroupAssembly
