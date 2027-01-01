import Paper.CycleCircuitCost
import Paper.CycleCircuitOrder
import Paper.SpecialUnitary

/-!
# Haar transfer for arbitrary matching schedules

The phase argument uses the actual list of gates. A fixed left translation
of every sampled gate is allowed, including the absorbed measurement basis.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.SpecialUnitary
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ}

/-- Independent choices of phase, one per occurrence, give a single final phase. -/
theorem gateList_phase {ι V : Type} [DecidableEq V] (e : ι → V × V)
    {U W : ι → Gate EdgeSpace} (h : SamePhase W U) (l : List ι)
    (ψ : State V) (a : ℂ) (ha : ‖a‖ = 1) :
    ∃ b : ℂ, ‖b‖ = 1 ∧
      applyGateList (l.map fun i => ((e i).1, (e i).2, W i)) (a • ψ) =
        b • applyGateList (l.map fun i => ((e i).1, (e i).2, U i)) ψ := by
  induction l generalizing ψ a with
  | nil => exact ⟨a, ha, rfl⟩
  | cons i l ih =>
    obtain ⟨z,hz,he⟩ := h i
    have hg : applyGate (e i) (W i) (a • ψ) = (z * a) • applyGate (e i) (U i) ψ := by
      funext x
      unfold applyGate
      simp only [he, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [List.map_cons, applyGateList, List.foldl_cons, Prod.mk.eta, hg]
    exact ih _ _ (by rw [norm_mul, hz, ha, mul_one])

theorem state_phase {U V : Gates σ L d} (h : SamePhase V U) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ state σ L d V = b • state σ L d U := by
  have he := gateList_phase (edges σ L d).get h (List.finRange _) (ketZero (Site L)) 1 norm_one
  rw [one_smul] at he
  exact he

theorem born_eq {U V : Gates σ L d} (h : SamePhase V U) : born σ L d V = born σ L d U := by
  obtain ⟨b,hb,he⟩ := state_phase h
  funext x
  rw [born_apply, born_apply, he, Pi.smul_apply, smul_eq_mul, norm_mul, hb, one_mul]

/-- Transfer any integrable statistic of the distribution of exact outcomes. -/
theorem born_transfer (f : ((Site L → Bool) → ℝ) → ℝ)
    (hi : Integrable (fun U => f (born σ L d U)) (circuitHaar (Index σ L d)))
    (W : Gates σ L d) :
    Integrable (fun S => f (born σ L d (W * embed S))) (productHaar (Index σ L d)) ∧
    (∫ S, f (born σ L d (W * embed S)) ∂productHaar (Index σ L d)) =
      ∫ U, f (born σ L d U) ∂circuitHaar (Index σ L d) :=
  transfer hi (fun _ _ h => congrArg f (born_eq h)) W

theorem shifted_transfer (σ : ℕ → Fin 4) (L d w : ℕ) (γ : ℝ) (W : Gates σ L d) :
    Integrable (fun S => retainedTV σ L d w γ (W * embed S)) (productHaar (Index σ L d)) ∧
    (∫ S, retainedTV σ L d w γ (W * embed S) ∂productHaar (Index σ L d)) =
      retainedError σ L d w γ := by
  rw [retainedError_integral]
  apply transfer (retainedTV_integrable σ L d w γ) _ W
  intro V U h
  unfold retainedTV
  rw [born_eq h]

theorem ideal_transfer (σ : ℕ → Fin 4) (L d w : ℕ) (γ : ℝ) :
    Integrable (fun S => retainedTV σ L d w γ (embed S)) (productHaar (Index σ L d)) ∧
    (∫ S, retainedTV σ L d w γ (embed S) ∂productHaar (Index σ L d)) =
      retainedError σ L d w γ := by
  simpa only [one_mul] using shifted_transfer σ L d w γ 1

theorem standard_retainedError (L d w : ℕ) (γ : ℝ) :
    retainedError standard L d w γ = AdaptiveWindow.retainedError L d w γ := rfl

theorem standard_meanResidual (L d : ℕ) (B C : Finset (Site L)) (i : Site L) :
    meanResidual standard L d B C i = SingleSiteConcrete.meanResidual L d B C i := rfl

end
end Paper.CycleCircuit
