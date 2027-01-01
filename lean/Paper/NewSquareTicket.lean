import Paper.NewSquareTicketCore
import Paper.NewBasicTicket

/-!
# The auxiliary mask rate inside the charged direct sampler

The mask computation gets the number of sites from the constructed
header. The target A and the width coefficient K are integer parameters
fixed before the random seed. The program never queries the noise rate.
-/
set_option autoImplicit false
namespace Paper.NewSquareTicket
open MeasureTheory Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.OracleInput (allowance bits rows configure configure_spec)
open Paper.SpecialUnitary (embed)
open Paper.NewBasicTicket (ticket g g_le)

variable {σ : ℕ → Fin 4} {L d T j : ℕ} {o : Service σ L d} {U : Gates σ L d}

def run (o : Service σ L d) (K M A : ℕ) (s : Tape L M) :
    (Site L → Bool) × ℕ :=
  let p := configure L d K M
  let q := p.1
  let t := ticket A q.n M
  let y := OperationalCost.core o q q.history t.1
    (OperationalCost.asTape q (configure_spec L d K M).1 s)
  (y.1, p.2 + 2 * q.n * q.b + y.2 + t.2)

theorem run_eq (o : Service σ L d) (K M A : ℕ) (s : Tape L M) :
    run o K M A s = atTicket o K M (ticket A (L*L) M) s := by
  have hn : (configure L d K M).1.n = L*L :=
    congrArg OracleInput.Header.n (configure_spec L d K M).1
  unfold run atTicket
  dsimp only
  rw [hn]

/-- Output law of the actual loop on independent uniform words. -/
theorem law (h : o.Entries U T j) (K M A : ℕ) :
    LabelWords.empirical (fun s : Tape L M => (run o K M A s).1) =
      OracleInput.law (build (wire (allowance d T j (L*L) M) M (o.transcript M)))
        (rows L K M) (bits (L*L) M) (g A (L*L) M) (2^bits (L*L) M/2) := by
  simp only [run_eq]
  exact ticket_law h K M (ticket A (L*L) M) (g_le _ _ _)

/-- Reply padding and time fields need not be measurable. -/
theorem draw_measurable {o : Ensemble σ L d → Service σ L d}
    (ho : Service.RegularEntries o) (hs : ∀ X, (o X).Entries (embed X) T j)
    (K M A : ℕ) (s : Tape L M) :
    Measurable (fun X => (run (o X) K M A s).1) := by
  simp only [run_eq]
  exact ticket_measurable ho hs K M (ticket A (L*L) M) (g_le _ _ _) s

/-- One polynomial covers the entire charge on every admissible
transcript and every seed, including the integer threshold calculation. -/
theorem polynomial (d K T j A : ℕ) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4) (L M : ℕ) (U : Gates σ L d)
      (o : Service σ L d), o.Entries U T j →
      ∀ s : Tape L M, (run o K M A s).2 ≤ B*(L*L+M+1)^q := by
  simp only [run_eq]
  exact ticket_polynomial d K T j (ticket := ticket A) (g_le A) (NewBasicTicket.polynomial A)

end Paper.NewSquareTicket
