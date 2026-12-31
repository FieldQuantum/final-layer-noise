import Paper.NewSamplerLaw
import Paper.NewUniformBlend

/-!
# The constant-cost accuracy parameter used in the near-one extension

Use M = 4 for the ordinary depolarizing sampler whenever the requested
tolerance is at least the chosen fixed cap. The program and its seed cost
do not depend on testing a real-valued noise threshold. Only the analysis
separates the larger and smaller mean loss regimes.
-/
set_option autoImplicit false
namespace Paper.NewSampler
open Real Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.CyclePrecision
open Paper.SpecialUnitary (embed productHaar)
variable {σ : ℕ → Fin 4} {L d K T j : ℕ} {γ Z : ℝ}

theorem target_nonneg (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (X : Ensemble σ L d) (x : Site L → Bool) :
    0 ≤ noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X)) x := by
  rw [SquareFar.noisyBorn_depolarizing]
  exact SquareFar.depol_nonneg h₀ h₁ (born_nonneg σ L d (embed X)) x

theorem target_sum (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (X : Ensemble σ L d) :
    ∑ x, noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X)) x = 1 := by
  rw [SquareFar.noisyBorn_depolarizing]
  exact SquareFar.depol_sum γ (born_sum σ L d (embed X))

/-- Cost on each input and each seed. This has no loss threshold. -/
theorem warm_cost (d K T j : ℕ) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4} {L : ℕ} {γ : ℝ}, 0 ≤ γ → γ ≤ 1 →
    ∀ (U : Gates σ L d) (o : Service σ L d), o.Model U γ T j →
    ∀ s : Tape L 4, (OperationalCost.run o K 4 none s).2 ≤ B*(L*L+1)^q := by
  obtain ⟨B,q,h⟩ := Service.polynomial d K T j
  refine ⟨3 * B * 5^q,q,?_⟩
  intro σ L γ h₀ h₁ U o hs s
  have ht := h σ L 4 U γ o h₀ h₁ hs s
  have hc : L*L+4+1 ≤ 5*(L*L+1) := by omega
  calc
    (OperationalCost.run o K 4 none s).2 ≤ 3 * (o.time K 4 s) :=
      (OperationalCost.run_simulates o K 4 s).2
    _ ≤ 3 * (B * (L*L+4+1)^q) := Nat.mul_le_mul_left _ ht
    _ ≤ 3 * (B * (5*(L*L+1))^q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc q))
    _ = _ := by rw [mul_pow]; ring

theorem warm_quarter (p : Simulation σ d K Z) (hL : 1 ≤ L)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (hs : ∀ X, (o X).Model (embed X) γ T j)
    (hr : Z * log 8 ≤ ↑(L*L) * γ) :
    let μ := productHaar (Index σ L d)
    let F := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X)))
      (LabelWords.empirical (fun s : Tape L 4 => (OperationalCost.run (o X) K 4 none s).1))
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ 1/4 := by
  intro μ F
  have hrate : Sufficient Z (L*L) γ (1/4) := Or.inl (by
    rw [show (2:ℝ)/(1/4) = 8 by norm_num]
    exact hr)
  have ha := p.accurate L 4 γ (1/4) hL (by norm_num) (by norm_num)
    (by norm_num) hrate h₀ h₁
  unfold F
  simp only [fun X => (OperationalCost.laws (o X) K 4).2.1]
  exact ha.service_mean ho hs

/-- The fallback estimate holds for any finite-tape program whose
output is measurable on each tape, regardless of the physical rate. -/
theorem bounded (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    {I : Type} [Fintype I] [Nonempty I] {f : Ensemble σ L d → I → Site L → Bool}
    (hf : ∀ s, Measurable (fun X => f X s)) :
    let μ := productHaar (Index σ L d)
    let F := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X)))
      (LabelWords.empirical (f X))
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ 1 :=
  NewBlend.mean_one (productHaar (Index σ L d))
    (fun X => noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X)))
    f (target_measurable h₀ h₁) (target_nonneg h₀ h₁) (target_sum h₀ h₁) hf

/-- The larger-loss branch uses the true rate without testing the
hypothesis below. Its error is integrable over every input ensemble. -/
theorem warm (p : Simulation σ d K Z) (hL : 1 ≤ L)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (hs : ∀ X, (o X).Model (embed X) γ T j) :
    let μ := productHaar (Index σ L d)
    let F := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X)))
      (LabelWords.empirical (fun s : Tape L 4 => (OperationalCost.run (o X) K 4 none s).1))
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ 1 ∧
    (Z * log 8 ≤ ↑(L*L) * γ → (∫ X, F X ∂μ) ≤ 1/4) := by
  obtain ⟨hi,hu⟩ := bounded h₀ h₁ (draw_measurable h₀ h₁ ho hs K 4)
  exact ⟨hi,hu,fun hr => (warm_quarter p hL h₀ h₁ ho hs hr).2⟩

end Paper.NewSampler
