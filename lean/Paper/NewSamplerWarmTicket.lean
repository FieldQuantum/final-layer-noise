import Paper.NewSamplerWarm
import Paper.NewSquareTicket

/-!
# Universal control of the artificial-mask branch

The integer ticket is independent of the physical readout probability.
The output is compared to the physical channel at that true probability
for every tape width and every ticket parameter, also outside the regime
in which the branch gives a strict improvement.
-/

set_option autoImplicit false
namespace Paper.NewSampler
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.CyclePrecision
open Paper.SpecialUnitary (embed productHaar)
variable {σ : ℕ → Fin 4} {L d T j : ℕ} {γ : ℝ}

theorem ticket_bounded (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    {o : Ensemble σ L d → Service σ L d} (ho : Service.RegularEntries o)
    (hs : ∀ X, (o X).Entries (embed X) T j) (K M A : ℕ) :
    let μ := productHaar (Index σ L d)
    let F := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d (embed X)))
      (LabelWords.empirical (fun s : Tape L M => (NewSquareTicket.run (o X) K M A s).1))
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ 1 :=
  bounded h₀ h₁ (NewSquareTicket.draw_measurable ho hs K M A)

end Paper.NewSampler
