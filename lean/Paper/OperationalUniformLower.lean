import Paper.OperationalUniform
import Paper.OperationalUniformBloch
import Paper.OperationalUniformInverse

/-! # A finite lower bound on fair-bit sampling error

The final gate touching a chosen wire absorbs any of its three Pauli
measurement bases. The ideal errors in those bases have equal expectations.
Combining the fixed-state inequality with the signed inverse gives a
lower bound for all physical depolarization rates and all positive depths.
-/
set_option autoImplicit false

namespace Paper.OperationalUniform
open Finset MeasureTheory Paper.Circuit Paper.AllToAll Paper.HaarMeasure Paper.SpecialUnitary
open FinalLayer (Gate Qubit tv)
open Paper.Empirical.Binary.Generator (H S)
noncomputable section

section Rotation

variable {V : Type} [DecidableEq V] [Fintype V]

/-- A rotation on one wire is a product rotation with identity elsewhere. -/
theorem rotate_one (v : V) (W : Gate Qubit) (ψ : State V) :
    applyAllSingles (fun w => if w = v then W else 1) ψ = applySingle v W ψ := by
  have h (l : List V) (hl : l.Nodup) (φ : State V) :
      applySingleList l (fun w => if w = v then W else 1) φ =
        if v ∈ l then applySingle v W φ else φ := by
    induction l generalizing φ with
    | nil => simp [applySingleList]
    | cons x l ih =>
      obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
      change applySingleList l _ (applySingle x (if x = v then W else 1) φ) = _
      rw [ih hl]
      by_cases he : x = v
      · subst x
        simp [hx]
      · simp [he,Ne.symm he,applySingle_one]
  rw [applyAllSingles,h _ (nodup_toList _)]
  simp

theorem continuous_idealError : Continuous (idealError (V := V)) := by
  unfold idealError tv bornProb
  refine (continuous_finset_sum _ fun x _ => ?_).div_const _
  exact (((continuous_apply (configBoolEquiv V x)).norm.pow 2).sub continuous_const).abs

theorem continuous_rotatedError (v : V) (W : Gate Qubit) :
    Continuous (fun ψ : State V => idealError (applySingle v W ψ)) := by
  apply continuous_idealError.comp
  exact continuous_pi fun _ => continuous_finset_sum _ fun _ _ =>
    continuous_const.mul (continuous_apply _)

/-- Equality of the two conditional means for every covering schedule.
The Haar shift acts on the gate occurrence, independently of its value. -/
theorem schedule_rotation (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2)
    (ht : ∀ v, (touchingIndices es v).Nonempty) (v : V) (W : Gate Qubit) :
    (∫ U, idealError (applySingle v W (state es (embed U))) ∂productHaar (Fin es.length)) =
      ∫ U, idealError (state es (embed U)) ∂productHaar (Fin es.length) := by
  let B (w : V) : Gate Qubit := if w = v then W else 1
  let A := absorbFactor es ht B
  have hs (U : GateTable es) : state es (A * U) = applySingle v W (state es U) :=
    (absorb_all_singles es hp ht B U (ketZero V)).symm.trans (rotate_one v W _)
  let f := idealError ∘ state es
  have hc : Continuous f := continuous_idealError.comp (continuous_pi (continuous_state es))
  have hi : Integrable f (circuitHaar (Fin es.length)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : ∀ U T, SamePhase U T → f U = f T := fun _ _ h => by
    simp only [f,Function.comp_apply,idealError,born_phase es h]
  have h := (SpecialUnitary.transfer hi hf A).2.trans (SpecialUnitary.transfer hi hf 1).2.symm
  simpa only [f,Function.comp_apply,one_mul,hs] using h

end Rotation

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ} {γ : ℝ}

theorem mean_rotation (hd : 0 < d) (v : V) (W : Gate Qubit) :
    expectation d (fun ψ => idealError (applySingle v W ψ)) =
      expectation d (idealError (V := V)) :=
  avg_congr fun σ => schedule_rotation (edges σ) (proper_edges σ) (schedule_covers hd σ) v W

theorem ideal_mean_lower (he : Even (Fintype.card V)) (hd : 0 < d) (v : V) :
    1/6 ≤ expectation d (idealError (V := V)) := by
  have h := expectation_mono d (f := fun _ : State V => 1/2) continuous_const
    ((continuous_idealError.add (continuous_rotatedError v H)).add (continuous_rotatedError v (H*S)))
    (three_bases_lower v)
  rw [expectation_const he, expectation_add d
    (continuous_idealError.add (continuous_rotatedError v H)) (continuous_rotatedError v (H*S)),
    expectation_add d continuous_idealError (continuous_rotatedError v H),
    mean_rotation hd v H,mean_rotation hd v (H*S)] at h
  linarith

theorem mean_lower_register (he : Even (Fintype.card V)) (v : V) (hd : 0 < d)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    (1-γ)^Fintype.card V / 6 ≤ expectation d (noisyError (V := V) h₀ h₁) := by
  rw [div_eq_mul_one_div]
  refine (mul_le_mul_of_nonneg_left (ideal_mean_lower he hd v)
    (pow_nonneg (sub_nonneg.mpr h₁) _)).trans ?_
  rw [← expectation_mul]
  apply expectation_mono d (continuous_const.mul continuous_idealError) (continuous_noisyError h₀ h₁)
  intro ψ _
  rw [noisyError,SquareFar.noisyBorn_depolarizing]
  exact depol_uniform_lower h₀ h₁ (bornProb ψ)

/-- Necessary finite-size constraint on the uniform sampler under the
physical SU(4) experiment. No upper or lower logarithmic depth coefficient
enters this inequality. -/
theorem mean_lower {n : ℕ} (he : Even n) (hn : 2 ≤ n) (hd : 0 < d)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    (1-γ)^n / 6 ≤ expectation d (noisyError (V := Fin n) h₀ h₁) := by
  have hv : Even (Fintype.card (Fin n)) := by rwa [Fintype.card_fin]
  simpa only [Fintype.card_fin] using
    mean_lower_register hv (⟨0,by omega⟩ : Fin n) hd h₀ h₁

/-- The independent U(4) experiment obeys the same necessary constraint. -/
theorem haarMean_lower {n : ℕ} (he : Even n) (hn : 2 ≤ n) (hd : 0 < d)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    (1-γ)^n / 6 ≤ haarMean d (noisyError (V := Fin n) h₀ h₁) := by
  rw [noisy_mean_eq]
  exact mean_lower he hn hd h₀ h₁

end
end Paper.OperationalUniform
