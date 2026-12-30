import Paper.GroupAssembly
import Paper.ShellTransferOrder

/-!
# From the S11 one-copy estimate to the S1 retained bound

The non-splitting geometry is required only for the large lattices in which
the tiling exists. No small lattice or window is omitted from the conclusion.
-/

set_option autoImplicit false
namespace Paper.GroupAssembly
open Real MeasureTheory Paper.ShellTransfer Paper.CycleCircuit Paper.SpecialUnitary
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {σ : ℕ → Fin 4} {d : ℕ}

/-- At the explicit depth, one-copy estimates are needed only for tilings
for which each edge of the last matching lies inside a single cell. -/
def ShellInput (σ : ℕ → Fin 4) (d : ℕ) : Prop :=
  ∀ L, 3*cells d*(ell d+1)*(ell d+1) ≤ L →
    ∀ P : Tiling L d, NoSplit P (σ (d-1)) → OneCopyEstimate σ P

theorem pairs_of_oneCopy (hd : 550 ≤ d) (hone : ShellInput σ d) :
    Pairs σ d (groupSide d) (3*cells d*(ell d+1)*(ell d+1)) := by
  intro L hL
  obtain ⟨P,_,hp⟩ := exists_pairEstimate σ hd hL (hone L hL)
  exact ⟨groups L d,asPartition hd P,hp⟩

theorem physical_of_oneCopy (hσ : Cyclic σ) (hd : 550 ≤ d) (hone : ShellInput σ d) :
    ∃ P : BandClosure.Parameters, Physical σ P d :=
  physical_of_pair hσ (by omega) (pairs_of_oneCopy hd hone)

theorem scale_of_oneCopy (hσ : Cyclic σ) (hd : 550 ≤ d) (hone : ShellInput σ d) :
    ∃ C c, Scale σ d C c :=
  scale_of_pair hσ (by omega) (pairs_of_oneCopy hd hone)

/-- The same coefficients work for every phase and ordering. -/
theorem uniform_scale_of_oneCopy (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ShellInput σ d → Scale σ d C c := by
  obtain ⟨C,c,hC,hc,H⟩ := scale_parameters (groupSide d) (3*cells d*(ell d+1)*(ell d+1))
  exact ⟨C,c,hC,hc,fun hσ hone => H hσ (by omega) (pairs_of_oneCopy hd hone)⟩

theorem retained_of_oneCopy (hσ : Cyclic σ) (hd : 550 ≤ d) (hone : ShellInput σ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
        let μ := productHaar (Index σ L d)
        let f := fun A => retainedTV σ L d w γ (embed A)
        let n : ℝ := ↑(L*L)
        Integrable f μ ∧ (∫ A, f A ∂μ) ≤ C * (n * exp (-c*w) + exp (-c*(n*γ))) := by
  obtain ⟨C,c,h⟩ := scale_of_oneCopy hσ hd hone
  exact ⟨C,c,h.large,h.pos,h.retained_ideal⟩

/-- The legacy fixed-order bounds use precisely the same retained error
as the identity permutation and phase of the cyclic model. -/
theorem Scale.to_standard {C c : ℝ} (h : Scale standard d C c) : SharpModel.Scale d C c :=
  ⟨h.large,h.pos,h.short⟩

theorem Physical.to_standard {P : BandClosure.Parameters} (h : Physical standard P d) :
    BandConsequences.Physical P d := h

theorem standard_scale_of_oneCopy (hd : 550 ≤ d) (hone : ShellInput standard d) :
    ∃ C c, SharpModel.Scale d C c := by
  obtain ⟨C,c,h⟩ := scale_of_oneCopy standard_cyclic hd hone
  exact ⟨C,c,h.to_standard⟩

theorem standard_physical_of_oneCopy (hd : 550 ≤ d) (hone : ShellInput standard d) :
    ∃ P, BandConsequences.Physical P d := by
  obtain ⟨P,h⟩ := physical_of_oneCopy standard_cyclic hd hone
  exact ⟨P,h.to_standard⟩

end
end Paper.GroupAssembly
