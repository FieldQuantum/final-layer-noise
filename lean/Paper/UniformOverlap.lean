import Paper.NewLogScaleRun
import Paper.NewSamplerWarm
import Paper.NewDepth

/-!
# Uniform overlap without a promise on the noise

At a fixed reciprocal precision 4, two runs of the charged loop use
independent tapes. One uses the supplied noise, the other computes
an auxiliary mask from an integer A. We charge both runs and select
one output with a fresh fair bit. Only the analysis splits at nγ = A.
-/
set_option autoImplicit false
namespace Paper.UniformAccuracy
open Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.CyclePrecision
open Paper.SpecialUnitary (embed productHaar)
open Paper.OracleInput (WidthConstant randomBits)
open Paper.NewLogScale (delta)
open Paper.DepthGeometry (Cyclic)
variable {σ : ℕ → Fin 4} {L d K A T j : ℕ} {C c γ Z : ℝ}

abbrev PairTape (L : ℕ) := Bool × Tape L 4 × Tape L 4

def blend (o : Service σ L d) (K A : ℕ) (s : PairTape L) :
    (Site L → Bool) × ℕ :=
  let a := OperationalCost.run o K 4 none s.2.1
  let b := NewSquareTicket.run o K 4 A s.2.2
  (if s.1 then a.1 else b.1, a.2 + b.2 + 1)

theorem blend_card (h : Simulation σ d K Z) (L : ℕ) :
    Fintype.card (PairTape L) = 2 ^ (1+randomBits (L*L) 4+randomBits (L*L) 4) :=
  NewBlend.tape_card (h.seed L 4) (h.seed L 4)

theorem blend_time (d K A T j : ℕ) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4} {L : ℕ} {γ : ℝ}, 0 ≤ γ → γ ≤ 1 →
    ∀ (U : Gates σ L d) (o : Service σ L d), o.Model U γ T j →
    ∀ s : PairTape L, (blend o K A s).2 ≤ B*(L*L+5)^q := by
  obtain ⟨B,q,h⟩ := NewSampler.warm_cost d K T j
  obtain ⟨D,r,g⟩ := NewSquareTicket.polynomial d K T j A
  refine ⟨B+D+1,q+r,?_⟩
  intro σ L γ h₀ h₁ U o ho s
  have ha := h h₀ h₁ U o ho s.2.1
  have hb := g σ L 4 U o ho.entries s.2.2
  have h₁' : (L*L+1)^q ≤ (L*L+5)^(q+r) := by
    apply le_trans (Nat.pow_le_pow_left (show L*L+1 ≤ L*L+5 by omega) q)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h₂' : (L*L+4+1)^r ≤ (L*L+5)^(q+r) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  unfold blend
  dsimp only
  rw [Nat.add_mul, Nat.add_mul, one_mul]
  exact Nat.add_le_add (Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ h₁'))
    (hb.trans (Nat.mul_le_mul_left _ h₂'))) (by exact Nat.one_le_pow _ _ (by omega))

theorem blend_mean (h : GroupAssembly.Scale σ d C c) (hw : WidthConstant C c K)
    (hk : 0 < K) (p : Simulation σ d K Z) (hL : 1 ≤ L)
    (hA : log (8*C) / c ≤ (A:ℝ)) (hZ : Z * log 8 ≤ (A:ℝ))
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (hs : ∀ X, (o X).Model (embed X) γ T j) :
    let μ := productHaar (Index σ L d)
    let F := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X)))
      (LabelWords.empirical (fun s : PairTape L => (blend (o X) K A s).1))
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ 1 - delta A / 2 := by
  refine NewBlend.mean_gap (productHaar (Index σ L d))
    (fun X => noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X)))
    (fun X s => (OperationalCost.run (o X) K 4 none s).1)
    (fun X s => (NewSquareTicket.run (o X) K 4 A s).1)
    (CyclePrecision.target_measurable h₀ h₁) (NewSampler.target_nonneg h₀ h₁)
    (NewSampler.target_sum h₀ h₁) (NewSampler.draw_measurable h₀ h₁ ho hs K 4)
    (NewSquareTicket.draw_measurable ho.entries (fun X => (hs X).entries) K 4 A) ?_
  rcases le_total (↑(L*L) * γ) (A:ℝ) with low | high
  · exact Or.inr (NewLogScale.extra_run h hw hk hL (show 2 ≤ 4 by decide)
      hA h₀ h₁ low ho hs).2
  · exact Or.inl ((NewSampler.warm_quarter p hL h₀ h₁ ho hs (hZ.trans high)).2.trans
      (by linarith [NewLogScale.delta_le A]))

end Paper.UniformAccuracy
