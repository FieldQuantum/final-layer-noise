import Paper.OperationalCostAccess
import Paper.LabelWordsCore

/-!
# Direct loop with an independently computed mask threshold

The ticket carries an integer threshold and the cost of producing it.
The program reads only the gate part of the oracle. It uses the same
configured bits, sliding width, direct sweep and fair fill as the usual
depolarizing sampler. The physical noise rate is not a program input.
-/
set_option autoImplicit false
namespace Paper.NewSquareTicket
open MeasureTheory Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.OracleInput (allowance bits rows rows_le configure configure_spec
  configure_cost header Header randomBits totalBudget service_polynomial)
open Paper.SpecialUnitary (embed)
open Paper.CycleColumns (bitFromInput_eq bitFromInput_costAt PolynomialIn)

variable {σ : ℕ → Fin 4} {L d T j M : ℕ} {o : Service σ L d} {U : Gates σ L d}

/-- Only the first projection of the ticket affects the output. The charge
adds configuration, independent random bits, gate reads, the direct loop,
and the second projection of the ticket, each once. -/
def atTicket (o : Service σ L d) (K M : ℕ) (t : ℕ × ℕ) (s : Tape L M) :
    (Site L → Bool) × ℕ :=
  let p := configure L d K M
  let q := p.1
  let y := OperationalCost.core o q q.history t.1
    (OperationalCost.asTape q (configure_spec L d K M).1 s)
  (y.1, p.2 + 2 * q.n * q.b + y.2 + t.2)

private theorem configured (o : Service σ L d) (K M : ℕ) (t : ℕ × ℕ) (s : Tape L M) :
    let q := header L d K M
    let y := OperationalCost.core o q q.history t.1 s
    atTicket o K M t s =
      (y.1, (configure L d K M).2 + randomBits (L*L) M + y.2 + t.2) := by
  have he (q : Header) (hq : q = header L d K M) :
      let z := OperationalCost.core o q q.history t.1 (OperationalCost.asTape q hq s)
      let y := OperationalCost.core o (header L d K M) (rows L K M) t.1 s
      (z.1, (configure L d K M).2 + 2 * q.n * q.b + z.2 + t.2) =
        (y.1, (configure L d K M).2 + randomBits (L*L) M + y.2 + t.2) := by
    subst q
    rfl
  exact he _ (configure_spec L d K M).1

private theorem charge {x y z p q r : ℕ} (h : x ≤ 3*(y+z)) (ha : y ≤ p) (hb : z ≤ q)
    {s : ℕ} (hs : s ≤ r) (u v t : ℕ) : s+u+x+t ≤ 3*(r+u+q+v+p)+t := by omega

/-- The output is pointwise equal to the simulation on the finite
transcript. All bounds hold on every seed, without averaging. -/
theorem ticket_spec (h : o.Entries U T j) (K M : ℕ) (t : ℕ × ℕ)
    (ht : t.1 ≤ 2 ^ bits (L*L) M) (s : Tape L M) :
    let a := allowance d T j (L*L) M
    let b := bits (L*L) M
    let ls := build (wire a M (o.transcript M))
    (atTicket o K M t s).1 = ReadoutSeeds.simulate ls (rows L K M) t.1 (2^b/2) s ∧
    (atTicket o K M t s).2 ≤ 3 * totalBudget d K a (L*L) M + t.2 := by
  have he := OperationalCost.core_simulates o (header L d K M) (rows L K M) t.1 s
  simp only [header, h.gates_eq, OperationalCost.Simulates, OperationalCost.pay] at he
  have ha := (h.available M).answers
  have hf := Nat.div_le_self (2^bits (L*L) M) 2
  rw [configured]
  exact ⟨he.1.trans (bitFromInput_eq ha (rows_le L K M) ht hf s),
    charge he.2 (bitFromInput_costAt ha K ht hf s) (h.gateTime_le M)
      (configure_cost L d K M (allowance d T j (L*L) M)) _ _ _⟩

theorem ticket_law (h : o.Entries U T j) (K M : ℕ) (t : ℕ × ℕ)
    (ht : t.1 ≤ 2 ^ bits (L*L) M) :
    LabelWords.empirical (fun s : Tape L M => (atTicket o K M t s).1) =
      OracleInput.law (build (wire (allowance d T j (L*L) M) M (o.transcript M)))
        (rows L K M) (bits (L*L) M) t.1 (2^bits (L*L) M/2) := by
  simp only [fun s => (ticket_spec h K M t ht s).1]
  rfl

theorem ticket_measurable {o : Ensemble σ L d → Service σ L d}
    (ho : Service.RegularEntries o) (hs : ∀ X, (o X).Entries (embed X) T j)
    (K M : ℕ) (t : ℕ × ℕ) (ht : t.1 ≤ 2 ^ bits (L*L) M) (s : Tape L M) :
    Measurable (fun X => (atTicket (o X) K M t s).1) := by
  let f : Raw σ L d → (Site L → Bool) := fun z =>
    ReadoutSeeds.simulate (build (wire (allowance d T j (L*L) M) M z))
      (rows L K M) t.1 (2^bits (L*L) M/2) s
  have he : (fun X => (atTicket (o X) K M t s).1) =
      fun X => f ((o X).transcript M) :=
    funext fun X => (ticket_spec (hs X) K M t ht s).1
  rw [he]
  exact (measurable_of_countable f).comp (ho.measurable M)

theorem ticket_polynomial (d K T j : ℕ) {ticket : ℕ → ℕ → ℕ × ℕ}
    (ht : ∀ n M, (ticket n M).1 ≤ 2 ^ bits n M)
    (hp : PolynomialIn (fun n M => (ticket n M).2)) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4) (L M : ℕ) (U : Gates σ L d)
      (o : Service σ L d), o.Entries U T j →
      ∀ s : Tape L M, (atTicket o K M (ticket (L*L) M) s).2 ≤ B*(L*L+M+1)^q := by
  obtain ⟨B,q,h⟩ := ((PolynomialIn.const 3).mul (service_polynomial d K T j)).add hp
  exact ⟨B,q,fun _ L M _ _ hs s =>
    (ticket_spec hs K M _ (ht (L*L) M) s).2.trans (h _ _)⟩

end Paper.NewSquareTicket
