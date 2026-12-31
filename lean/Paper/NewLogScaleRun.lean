import Paper.NewLogScaleMean
import Paper.NewSquareTicket

/-!
# Low-noise performance of the charged artificial-mask program

The ticket and width are computed by the sampler. The bound applies
to the distribution obtained from its finite uniform tapes. No auxiliary
probabilities or postselection are supplied as inputs.
-/
set_option autoImplicit false
namespace Paper.NewLogScale
open Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.OracleInput Paper.ChannelsConcrete Paper.SpecialUnitary
noncomputable section
variable {σ : ℕ → Fin 4} {L d K T j M A : ℕ} {C c γ : ℝ}

theorem extra_run (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hk : 0 < K) (hL : 1 ≤ L) (hM : 2 ≤ M)
    (hA : log (8*C) / c ≤ (A:ℝ))
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hr : (↑(L*L):ℝ) * γ ≤ (A:ℝ))
    {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (hs : ∀ X, (o X).Model (embed X) γ T j) :
    let μ := productHaar (Index σ L d)
    let F := fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed X)))
      (LabelWords.empirical (fun s : Tape L M => (NewSquareTicket.run (o X) K M A s).1))
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ 1 - delta A := by
  intro μ F
  let g := NewBasicTicket.g A (L*L) M
  obtain ⟨_, _, hl, hu⟩ := NewBasicTicket.bounds (A := A) (Nat.mul_pos hL hL)
    (show 1 ≤ M by omega)
  have he (X : Ensemble σ L d) :
      LabelWords.empirical (fun s : Tape L M => (NewSquareTicket.run (o X) K M A s).1) =
        extraLaw (o X) T j K M g :=
    NewSquareTicket.law (hs X).entries K M A
  unfold F
  simp only [he]
  exact extra_mean h hK hk hL hM hA (NewBasicTicket.g_le _ _ _) hl hu hγ hγ' hr ho hs

end
end Paper.NewLogScale
