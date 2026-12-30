import Paper.EffectServiceWitness
import Paper.OracleInputRunnable
import Paper.CyclePrecisionFixedResult

/-!
# Witnesses for the scalar and supplied-mask interfaces

The same measurable selection works at every width, depth, and accuracy.
It is noncomputable on general real data. The assigned charges cover the
reply words, while obtaining arbitrary real digits is the oracle's task.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision.Service
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.CycleCircuit Paper.OracleInput Paper.FixedCount Paper.LossCount
open Paper.SpecialUnitary (embed productHaar)
open Paper.EffectSampler.Service (entrySelection entry_re entry_im rounded rounded_certified)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K k : ℕ} {γ ε Z : ℝ}

def selection (U : Gates σ L d) (γ : ℝ) : Service σ L d :=
  ⟨entrySelection U,fun p => rounded p γ⟩

theorem selection_model (U : Gates σ L d) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    (selection U γ).Model U γ 16 1 :=
  ⟨entry_re U,entry_im U,fun p =>
    rounded_certified _ p (by rw [abs_of_nonneg hγ]; linarith)⟩

theorem selection_regular (γ : ℝ) :
    Regular fun S : Ensemble σ L d => selection (embed S) γ := by
  let N : Site L → QubitChannel := fun _ => depolarizingChannel 0 le_rfl zero_le_one
  exact ⟨(Paper.EffectSampler.Service.selection_regular (σ := σ) (d := d) N).entries,
    fun _ => measurable_const⟩

theorem exists_regular (σ : ℕ → Fin 4) (L d : ℕ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    ∃ o : Ensemble σ L d → Service σ L d, Regular o ∧
      ∀ S, (o S).Model (embed S) γ 16 1 :=
  ⟨fun S => selection (embed S) γ,selection_regular γ,fun _ => selection_model _ hγ hγ'⟩

theorem selection_mean (h : OracleGuarantee σ d K Z)
    (hL : 1 ≤ L) (hε : 0 < ε) (hε' : ε ≤ 1) (hr : Sufficient Z (L*L) γ ε)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    let μ := productHaar (Index σ L d)
    let F := fun S : Ensemble σ L d =>
      tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed S)))
        ((selection (embed S) γ).distribution K ⌈1/ε⌉₊)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε := by
  obtain ⟨_,_,hp⟩ := h 16 1
  exact (hp L γ ε hL hε hε' hr hγ hγ').2.2.2.2 _
    (selection_regular γ) (fun _ => selection_model _ hγ hγ')

theorem selection_fixed (h : FixedGuarantee σ d K Z)
    (hL : 1 ≤ L) (hk : k ≤ L*L) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hr : Z * Real.log (2/ε) ≤ k) :
    let μ := productHaar (Index σ L d)
    let F := fun S (X : Ensemble σ L d) =>
      (selection (embed X) 0).fixedTV K k ⌈1/ε⌉₊ 0 S X
    (∀ S, S.card = k → Integrable (F S) μ) ∧
    uniformMean k (fun S => ∫ X, F S X ∂μ) ≤ ε := by
  obtain ⟨_,_,hp⟩ := h 16 1
  exact (hp L k ε hL hk hε hε' hr).2.2.2.2 (fun _ X => selection (embed X) 0)
    (fun _ _ => (selection_regular 0).entries)
    (fun _ _ _ => (selection_model _ le_rfl zero_le_one).entries)

end
end Paper.CyclePrecision.Service
