import Paper.LiteralScale
import Paper.SquareFarContrast
import Paper.CyclePrecisionWorst

/-!
# S8 at inverse polynomial accuracy with the finite-bit program

For each fixed depth from 550 onward, a logarithmic expected number of
losses suffices for the program even under the worst legal numerical
replies to its queries. Uniform sampling has limiting mean error one
on the very same noise sequence.
-/

set_option autoImplicit false
namespace Paper.SquareFar
open Real MeasureTheory Filter Topology
open Paper.CyclePrecision
open Paper.CycleCircuit (standard Index standard_cyclic)
open Paper.SpecialUnitary (productHaar)
noncomputable section

variable {L d K : ℕ} {Z A : ℝ}

/-- The clipping only concerns finitely many small sizes. -/
def admissibleRate (A : ℝ) (n : ℕ) : Set.Icc (0:ℝ) 1 :=
  ⟨min 1 (max 0 (logRate A n)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem admissibleRate_eq (hA : 0 ≤ A) :
    ∀ᶠ n in atTop, (admissibleRate A n : ℝ) = logRate A n := by
  filter_upwards [eventually_ge_atTop 1,(logRate_zero A).eventually_le_const zero_lt_one]
    with n hn hu
  exact (congrArg (min (1:ℝ)) (max_eq_right (logRate_nonneg hA hn))).trans (min_eq_right hu)

def programMean (L d K : ℕ) (γ : Set.Icc (0:ℝ) 1) : ℝ :=
  ∫ S, worst γ.property.1 γ.property.2 K (L*L) S ∂productHaar (Index standard L d)

theorem programMean_nonneg (L d K : ℕ) (γ : Set.Icc (0:ℝ) 1) :
    0 ≤ programMean L d K γ := by
  refine integral_nonneg fun S => ?_
  exact (contribution_bounds γ.property.1 γ.property.2 K (L*L) default S).1.trans
    (contribution_le_worst γ.property.1 γ.property.2 K (L*L) default S)

theorem sufficient_log {n : ℕ} (hn : 1 ≤ n) (hA : 2*Z ≤ A) :
    Sufficient Z n (logRate A n) ((n:ℝ)⁻¹) := by
  right
  have h := (Nat.cast_le (α := ℝ)).mpr hn
  have hp : (1:ℝ) ≤ n := by simpa using h
  have hx : (0:ℝ) < n := zero_lt_one.trans_le hp
  rw [div_inv_eq_mul, log_mul hx.ne' hx.ne', logRate]
  apply div_le_div_of_nonneg_right _ hx.le
  linarith [mul_le_mul_of_nonneg_right hA (log_nonneg hp)]

theorem programMean_bound (h : Simulation standard d K Z) (hA : 2*Z ≤ A) :
    ∀ᶠ L : ℕ in atTop, programMean L d K (admissibleRate A (L^2)) ≤ (↑(L^2) : ℝ)⁻¹ := by
  have hs : Tendsto (fun L : ℕ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  have ha : 0 ≤ A := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.ratePositive.le).trans hA
  filter_upwards [eventually_ge_atTop 1,hs.eventually (admissibleRate_eq ha)] with L hL hγ
  have hn : 1 ≤ L^2 := one_le_pow₀ hL
  have hn' : (1:ℝ) ≤ ↑(L^2) := by exact_mod_cast hn
  have hn0 : (0:ℝ) < ↑(L^2) := zero_lt_one.trans_le hn'
  have hr : Sufficient Z (L*L) (admissibleRate A (L^2)) ((↑(L^2):ℝ)⁻¹) := by
    rw [hγ, ← sq]
    exact sufficient_log hn hA
  have hM : (1:ℝ) ≤ (↑(L^2):ℝ)⁻¹ * ↑(L*L) := by rw [← sq,inv_mul_cancel₀ hn0.ne']
  have ht := h.accurate L (L*L) _ _ hL (inv_pos.mpr hn0) (inv_le_one_of_one_le₀ hn') hM hr
    (admissibleRate A (L^2)).property.1 (admissibleRate A (L^2)).property.2
  exact ht.worst_mean.2

theorem programMean_zero (h : Simulation standard d K Z) (hA : 2*Z ≤ A) :
    Tendsto (fun L => programMean L d K (admissibleRate A (L^2))) atTop (𝓝 0) := by
  have hn : Tendsto (fun L : ℕ => (↑(L^2) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn.inv_tendsto_atTop
    (Eventually.of_forall fun _ => programMean_nonneg _ _ _ _) (programMean_bound h hA)

theorem admissible_uniform (d : ℕ) (ha : 0 ≤ A) :
    Tendsto (fun L => meanTV L d (admissibleRate A (L^2))) atTop (𝓝 1) := by
  let γ : ℕ → ℝ := fun n => (admissibleRate A n : ℝ)
  have he : γ =ᶠ[atTop] logRate A := admissibleRate_eq ha
  have ht : Tendsto γ atTop (𝓝 0) := (logRate_zero A).congr' he.symm
  have h₀ : ∀ᶠ n in atTop, 0 ≤ γ n :=
    Eventually.of_forall fun n => (admissibleRate A n).property.1
  exact far_uniform_limit d γ h₀ ht

/-- The same fixed program works for all large enough logarithmic loss
coefficients. The polynomial runtime and random-bit statements are part
of the simulation certificate. -/
theorem program_vs_uniform (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), Simulation standard d K Z ∧ ∀ A ≥ 2*Z,
      (∀ᶠ n in atTop, (admissibleRate A n : ℝ) = A * log n / n) ∧
      (∀ᶠ L : ℕ in atTop, programMean L d K (admissibleRate A (L^2)) ≤ (↑(L^2) : ℝ)⁻¹) ∧
      Tendsto (fun L => programMean L d K (admissibleRate A (L^2))) atTop (𝓝 0) ∧
      Tendsto (fun L => meanTV L d (admissibleRate A (L^2))) atTop (𝓝 1) := by
  obtain ⟨_,_,_,_,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,Z,h⟩ := simulation_of_scale (H standard_cyclic)
  refine ⟨K,Z,h,?_⟩
  intro A hA
  have ha : 0 ≤ A := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.ratePositive.le).trans hA
  exact ⟨admissibleRate_eq ha,programMean_bound h hA,programMean_zero h hA,
    admissible_uniform d ha⟩

end
end Paper.SquareFar
