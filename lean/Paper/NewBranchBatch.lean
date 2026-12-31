import Paper.OperationalCostResult
import Paper.CyclePrecisionWitness

/-!
# Finite inputs to the charged sampler

Only two requested precisions occur in a run. A finite answer table
suffices even when the caller has no service for other precisions. The
proof below extends the table mathematically, but the implemented loop
takes just the table. Both output and charge agree on every tape.
-/
set_option autoImplicit false
namespace Paper.NewBranch
open MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.OperationalCost (matrix load core asTape run)
open Paper.OracleInput (header Header gateBits bits configure_spec)
open Paper.RouteCostModel (Call digits exactValue reply)
open Paper.SpecialUnitary (embed)

variable {σ : ℕ → Fin 4} {L d K M T j : ℕ} {γ : ℝ}

/-- One signed dyadic, field length and input charge per real component,
and one more for the noise probability. -/
abbrev Batch (σ : ℕ → Fin 4) (L d : ℕ) := Call σ L d → Reply

def Accept (U : Gates σ L d) (γ : ℝ) (M T j : ℕ) (z : Batch σ L d) : Prop :=
  ∀ i : Call σ L d, (z i).Certified (digits M i + 1)
    (T * (L*L + (digits M i + 1) + 1)^j) (exactValue U γ i)

def Regular (z : Ensemble σ L d → Batch σ L d) : Prop :=
  ∀ i, Measurable (fun X => (z X i).data)

def table (z : Batch σ L d) : Service σ L d :=
  ⟨fun k a b t _ => z (some ((k,a,b),t)), fun _ => z none⟩

/-- Direct finite-input loop. The tolerance scan is charged separately. -/
def sample (K M : ℕ) (z : Batch σ L d) (s : Tape L M) : (Site L → Bool) × ℕ :=
  run (table z) K M none s

private theorem run_at_header (o : Service σ L d) (K M : ℕ) (s : Tape L M) :
    let q := header L d K M
    let u := o.control K M
    let y := core o q q.history u.2.1 s
    run o K M none s = (y.1,u.2.2.1 + 2*q.n*q.b + u.2.2.2 + y.2) := by
  have h (q : Header) (hq : q = header L d K M) :
      let u := o.control K M
      let y := core o q q.history u.2.1 (asTape q hq s)
      let a := header L d K M
      let b := core o a a.history u.2.1 s
      (y.1,u.2.2.1 + 2*q.n*q.b + u.2.2.2 + y.2) =
        (b.1,u.2.2.1 + 2*a.n*a.b + u.2.2.2 + b.2) := by
    subst q
    rfl
  exact h _ (o.header_eq K M)

/-- Equality of pairs, including the exact charge, with no promise about
the entries. Padding and prices are part of the finite input. -/
theorem sample_eq (o : Service σ L d) (K M : ℕ) (s : Tape L M) :
    sample K M (reply o M) s = run o K M none s := by
  have hc : (table (reply o M)).control K M = o.control K M := by
    simp only [Service.control, (configure_spec L d K M).1, header, table, reply]
  have hm : matrix (table (reply o M)) (gateBits L d M) (gateBits L d M + 2) =
      matrix o (gateBits L d M) (gateBits L d M + 2) := rfl
  unfold sample
  rw [run_at_header, run_at_header o, hc]
  simp only [header, core, load, hm]

theorem extract {o : Service σ L d} {U : Gates σ L d}
    (ho : o.Model U γ T j) (M : ℕ) :
    Accept U γ M T j (reply o M) := by
  rintro (_|⟨⟨k,a,b⟩,_|_⟩)
  · exact ho.noise _
  · exact ho.re k a b _
  · exact ho.im k a b _

theorem extract_regular {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (M : ℕ) :
    Regular (fun X => reply (o X) M) := by
  rintro (_|⟨⟨k,a,b⟩,t⟩)
  · exact ho.rates _
  · exact ho.entries k a b t _

/-- The following extension is used only in the proof. -/
noncomputable def extend (M : ℕ) (γ : ℝ) (X : Ensemble σ L d) (z : Batch σ L d) :
    Service σ L d :=
  let o := Service.selection (embed X) γ
  ⟨fun k a b t p => if p = gateBits L d M + 2 then z (some ((k,a,b),t))
                    else o.entry k a b t p,
   fun p => if p = bits (L*L) M + 1 then z none else o.rate p⟩

theorem reply_extend (M : ℕ) (γ : ℝ) (X : Ensemble σ L d) (z : Batch σ L d) :
    reply (extend M γ X z) M = z := by
  funext i
  cases i with
  | none => simp [reply, extend]
  | some i => rcases i with ⟨⟨k,a,b⟩,t⟩; simp [reply, extend]

theorem sample_extend (K M : ℕ) (γ : ℝ) (X : Ensemble σ L d)
    (z : Batch σ L d) (s : Tape L M) :
    sample K M z s = run (extend M γ X z) K M none s := by
  simpa only [reply_extend] using sample_eq (extend M γ X z) K M s

theorem extend_regular {z : Ensemble σ L d → Batch σ L d} (hz : Regular z)
    (M : ℕ) (γ : ℝ) :
    Service.Regular (fun X => extend M γ X (z X)) := by
  have hr := Service.selection_regular (σ := σ) (L := L) (d := d) γ
  constructor
  · intro k a b t p
    by_cases h : p = gateBits L d M + 2
    · simpa only [extend, if_pos h] using hz (some ((k,a,b),t))
    · simpa only [extend, if_neg h] using hr.entries k a b t p
  · intro p
    by_cases h : p = bits (L*L) M + 1
    · simpa only [extend, if_pos h] using hz none
    · simpa only [extend, if_neg h] using hr.rates p

theorem Accept.widen {U : Gates σ L d} {z : Batch σ L d}
    (hz : Accept U γ M T j z) {A r : ℕ} (hT : T ≤ A) (hj : j ≤ r) :
    Accept U γ M A r z :=
  fun i => (hz i).within (Nat.mul_le_mul hT (Nat.pow_le_pow_right (Nat.succ_pos _) hj))

theorem extend_model {X : Ensemble σ L d} {z : Batch σ L d}
    (hz : Accept (embed X) γ M T j z) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hT : 16 ≤ T) (hj : 1 ≤ j) :
    (extend M γ X z).Model (embed X) γ T j := by
  have hs := Service.selection_model (embed X) h0 h1
  have hp (p : ℕ) : 16 * (L*L+p+1)^1 ≤ T * (L*L+p+1)^j :=
    Nat.mul_le_mul hT (Nat.pow_le_pow_right (Nat.succ_pos _) hj)
  constructor
  · intro k a b p
    by_cases h : p = gateBits L d M + 2
    · subst p
      simp only [extend, if_true]
      exact hz (some ((k,a,b),false))
    · simpa only [extend, if_neg h] using (hs.re k a b p).within (hp p)
  · intro k a b p
    by_cases h : p = gateBits L d M + 2
    · subst p
      simp only [extend, if_true]
      exact hz (some ((k,a,b),true))
    · simpa only [extend, if_neg h] using (hs.im k a b p).within (hp p)
  · intro p
    by_cases h : p = bits (L*L) M + 1
    · subst p
      simp only [extend, if_true]
      exact hz none
    · simpa only [extend, if_neg h] using (hs.noise p).within (hp p)

theorem inhabited_inputs (σ : ℕ → Fin 4) (L d M : ℕ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∃ z : Ensemble σ L d → Batch σ L d, Regular z ∧
      ∀ X, Accept (embed X) γ M 16 1 (z X) := by
  obtain ⟨o,hreg,ho⟩ := Service.exists_regular σ L d h0 h1
  exact ⟨fun X => reply (o X) M, extract_regular hreg M, fun X => extract (ho X) M⟩

end Paper.NewBranch
