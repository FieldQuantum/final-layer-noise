import Paper.ShellCutDensity

/-!
# The conditional bound over all mixed input densities

The same trace-one positive matrix is used for every Pauli word
and every untouched output pattern. The lower bound comes from
the physical disintegration and the upper bound from signed swaps.
-/
set_option autoImplicit false
namespace Paper.ShellCut.Cut

open Finset FinalLayer MeasureTheory Paper.Circuit Paper.CircuitDisintegration
open Paper.CycleCircuit Paper.LocalGeometry
open scoped ComplexOrder
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d) (M : Finset (Site L))
  (keep : Finset ↥(C.allowed ∩ M) → Prop) (h : Nonempty C.Wire)

def pairedCost (ρ : Mat (Register C.Wire C.Aux)) : ℝ :=
  ∑ a : C.Pattern M, ∑ q, C.inputCoeff M keep h a q *
    (ρ * jointPauli q (C.sign M a)).trace.re ^ 2

def cutMass : ℝ :=
  ∑ a : C.Pattern M, ∑ H ∈ retainedLabels (C.inputCoeff M keep h a),
    swapFlow C.relaxedSites (C.edge h) C.activeList.length H

def densityRange : Set ℝ :=
  C.pairedCost M keep h '' {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

theorem densityRange_le {b : ℝ} (hb : b ∈ C.densityRange M keep h) :
    b ≤ C.cutMass M keep h := by
  obtain ⟨ρ,⟨hρ,ht⟩,rfl⟩ := hb
  exact sum_le_sum fun a _ => C.mixed_input M keep h a hρ ht

section Average
variable {Ξ : Type} [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
  (ψ : Ξ → Config C.Wire → C.Aux → ℂ)
  (hn : ∀ ξ, ∑ x, ∑ a, ‖ψ ξ x a‖ ^ 2 = 1)
  (hm : ∀ x a, Measurable (fun ξ => ψ ξ x a))

include hn hm in
theorem paired_transport (a : C.Pattern M) :
    (∑ p, selected C.relaxedSites (fun _ : Fin 0 => ∅) (C.family M keep a) p *
      heisAvg μ₀ ψ (C.sign M a) C.activeList 0 p) =
    ∑ q, C.inputCoeff M keep h a q * ∫ u, measuredSquare ψ (C.sign M a) q u ∂μ₀ := by
  let E := fun j => ({C.edge h j} : Matching C.Wire)
  let c := selected C.relaxedSites (fun _ : Fin 0 => ∅) (C.family M keep a)
  let f := heisAvg μ₀ ψ (C.sign M a) C.activeList
  have hp : ∀ j, j < C.activeList.length → HaarPass (E j) (f j) (f (j+1)) := by
    intro j hj
    rw [show E j = {C.edge h j} by rfl,edge,dif_pos hj]
    exact heisAvg_haarPass μ₀ ψ hn hm _ (C.sign_bound M a) C.activeList C.active_proper j hj
  rw [sweep_transport E C.activeList.length c f hp]
  exact sum_congr rfl fun p _ =>
    congrArg (C.inputCoeff M keep h a p * ·) (heisAvg_end μ₀ ψ _ _ _)

include hn hm in
theorem paired_mean :
    (∑ a : C.Pattern M, ∑ q, C.inputCoeff M keep h a q *
      ∫ u, measuredSquare ψ (C.sign M a) q u ∂μ₀) ≤ sSup (C.densityRange M keep h) := by
  let χ := fun (a : C.Pattern M) (q : Word C.Wire) (u : Ξ) =>
    C.inputCoeff M keep h a q * measuredSquare ψ (C.sign M a) q u
  have hi (a : C.Pattern M) (q : Word C.Wire) : Integrable (χ a q) μ₀ :=
    (measuredSquare_integrable μ₀ ψ hn hm _ (C.sign_bound M a) q).const_mul _
  have hj (a : C.Pattern M) : Integrable (fun u => ∑ q, χ a q u) μ₀ :=
    integrable_finset_sum univ fun q _ => hi a q
  have hb : BddAbove (C.densityRange M keep h) :=
    ⟨C.cutMass M keep h, fun _ => C.densityRange_le M keep h⟩
  have hc (u : Ξ) : ∑ a, ∑ q, χ a q u ≤ sSup (C.densityRange M keep h) := by
    apply le_csSup hb
    refine ⟨jointDensity (ψ u),⟨jointDensity_pos _,jointDensity_trace _ (hn u)⟩,?_⟩
    simp only [pairedCost,χ,measuredSquare_trace]
  have h₀ := integral_mono (integrable_finset_sum univ fun a _ => hj a)
    (integrable_const (sSup (C.densityRange M keep h))) hc
  rw [integral_finset_sum _ (fun a _ => hj a),
    show (∫ _ : Ξ, sSup (C.densityRange M keep h) ∂μ₀) =
      sSup (C.densityRange M keep h) by simp] at h₀
  refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) h₀
  rw [integral_finset_sum _ (fun q _ => hi a q)]
  exact sum_congr rfl fun q _ => (integral_const_mul _ _).symm

end Average

/-- Supremum over arbitrary trace-one positive inputs after the Haar
Pauli updates, bounded by the exact set R for each idle choice. -/
theorem density_sup :
    (avgNorm (flipMeasure σ L d M) (scaleCoeff (table σ L d M) (C.selector M keep))) ^ 2 ≤
      sSup (C.densityRange M keep h) ∧
      sSup (C.densityRange M keep h) ≤ C.cutMass M keep h := by
  obtain ⟨Ξ, _, μ₀, _, ψ, hn, hm, hb⟩ := C.conditional_twirl M keep 0
  refine ⟨hb.trans ?_,csSup_le ?_ (fun _ => C.densityRange_le M keep h)⟩
  · refine (le_of_eq (sum_congr rfl fun a _ => C.paired_transport M keep h μ₀ ψ hn hm a)).trans
      (C.paired_mean M keep h μ₀ ψ hn hm)
  · obtain ⟨ξ,_⟩ := nonempty_of_measure_ne_zero (show μ₀ Set.univ ≠ 0 by simp)
    exact ⟨_,jointDensity (ψ ξ),⟨jointDensity_pos _,jointDensity_trace _ (hn ξ)⟩,rfl⟩

end
end Paper.ShellCut.Cut
