import Paper.NewBandMask

/-!
# Finite-size and zero-retention cases of the basic estimate

A spin shift is between zero and two for any probability distribution.
This uses no restriction on the gate schedule or the window width.
-/
set_option autoImplicit false
namespace Paper.NewBand
open Finset Real FinalLayer MeasureTheory
open Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.SpecialUnitary
noncomputable section
variable {L d w : ℕ} {σ : ℕ → Fin 4} {γ : ℝ}

theorem normalized (σ : ℕ → Fin 4) (d : ℕ) (W : Site L → Gate Qubit)
    (U : Index σ L d → SU4) : ∑ x, measurement σ L d W U x = 1 := by
  have hf (vs : List (Site L)) (ψ : State (Site L)) :
      normSqState (vs.foldl (fun s v => applySingle v (W v) s) ψ) = normSqState ψ := by
    induction vs generalizing ψ with
    | nil => rfl
    | cons v vs ih => exact (ih _).trans (applySingle_normSq v (W v) ψ)
  exact bornProb_sum _ ((hf (univ : Finset (Site L)).toList _).trans
    (state_normalized σ L d (embed U)))

theorem bounded {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    0 ≤ deltaSite p T w i ∧ deltaSite p T w i ≤ 2 := by
  constructor
  · unfold deltaSite
    split
    · exact sum_nonneg fun x _ => mul_nonneg (hp x) (abs_nonneg _)
    · exact le_rfl
  · rw [← div_le_one (by norm_num : (0:ℝ) < 2),ReviewBandchain.deltaSite_bit]
    split
    · refine le_trans ?_ hs.le
      refine sum_le_sum fun x _ => mul_le_of_le_one_right (hp x) ?_
      have h₁ := condFalseOn_bounds hp (T ∩ pastOf i) i x
      have h₂ := condFalseOn_bounds hp (retainedWindow T w i) i x
      simp only [condBitOn, bit, if_true]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact zero_le_one

theorem mean_le_two (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (σ : ℕ → Fin 4) (d w : ℕ)
    (W : Site L → Gate Qubit) (i : Site L) : mean σ d w W γ i ≤ 2 := by
  have hm : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    simpa only [powerset_univ] using mask_normalized (I := Site L) γ
  refine le_trans (b := ∑ S : Finset (Site L), maskWeight γ S * 2) ?_
    (by rw [← sum_mul,hm,one_mul])
  refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _))
  have hb (U : Index σ L d → SU4) :=
    bounded (bornProb_nonneg _) (normalized σ d W U) (univ \ S) w i
  refine le_trans (b := ∫ _U, (2:ℝ) ∂productHaar (Index σ L d)) ?_ (by simp)
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun U => (hb U).1)
    (integrable_const _) (Filter.Eventually.of_forall fun U => (hb U).2)


theorem mean_one (σ : ℕ → Fin 4) (d w : ℕ) (W : Site L → Gate Qubit)
    (i : Site L) : mean σ d w W 1 i = 0 := by
  unfold mean
  apply sum_eq_zero
  intro S _
  rw [ReviewMaskavg.certain_loss]
  by_cases h : S = univ
  · simp [h,shift,deltaSite]
  · rw [if_neg h,zero_mul]

end
end Paper.NewBand
