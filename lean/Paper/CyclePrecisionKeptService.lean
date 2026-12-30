import Paper.CyclePrecisionAccess
import Paper.CyclePrecisionConfidence

/-!
# A supplied-mask oracle program

The probability query is unused. Gate entries are requested at the
configured precision and adapted directly from their returned lengths.
The access service may depend on the supplied mask.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision.Service
open Finset MeasureTheory Paper.Sampler FinalLayer Paper.Circuit Paper.OracleInput Paper.ReadoutSeeds
open Paper.CycleCircuit Paper.CycleColumns Paper.TensorCost
open Paper.SpecialUnitary (embed productHaar)

variable {σ : ℕ → Fin 4} {L d K M T j : ℕ}
variable {o : Service σ L d} {U : Gates σ L d}

/-- S6 requires only the gate access part of the service. -/
structure Entries (o : Service σ L d) (U : Gates σ L d) (T j : ℕ) : Prop where
  re : ∀ k a b p, (o.entry k a b false p).Certified p
    (T*((L*L)+p+1)^j) ((U k).val a b).re
  im : ∀ k a b p, (o.entry k a b true p).Certified p
    (T*((L*L)+p+1)^j) ((U k).val a b).im

theorem Model.entries {γ : ℝ} (h : o.Model U γ T j) : o.Entries U T j := ⟨h.re,h.im⟩

theorem Entries.available (h : o.Entries U T j) (M : ℕ) :
    Available U (allowance d T j (L*L) M) M (o.transcript M) :=
  ⟨fun k a b => ⟨(h.re k a b _).valid, (h.im k a b _).valid⟩,
   fun k a b => ⟨(h.re k a b _).lengths, (h.im k a b _).lengths⟩⟩

theorem Entries.re_bound (h : o.Entries U T j) (M : ℕ) (k : Index σ L d)
    (a b : EdgeSpace) :
    (o.entry k a b false (gateBits L d M+2)).Certified (gateBits L d M+2)
      (allowance d T j (L*L) M) ((U k).val a b).re :=
  h.re _ _ _ _

theorem Entries.im_bound (h : o.Entries U T j) (M : ℕ) (k : Index σ L d)
    (a b : EdgeSpace) :
    (o.entry k a b true (gateBits L d M+2)).Certified (gateBits L d M+2)
      (allowance d T j (L*L) M) ((U k).val a b).im :=
  h.im _ _ _ _

theorem Entries.gates_eq (h : o.Entries U T j) (M : ℕ) :
    let r := gateBits L d M
    o.gates r (r+2) = wire (allowance d T j (L*L) M) M (o.transcript M) := by
  intro r
  funext k a b
  simp only [gates,wire,gateReply,transcript,r,
    ((h.re_bound M k a b).read_spec (gateBits L d M+1)).1,
    ((h.im_bound M k a b).read_spec (gateBits L d M+1)).1]

theorem Entries.gateTime_le (h : o.Entries U T j) (M : ℕ) :
    let r := gateBits L d M
    o.gateTime r (r+2) ≤ replyBudget (allowance d T j (L*L) M) r d (L*L) := by
  intro r
  unfold gateTime replyBudget
  apply (sum_le_sum (s := univ) fun i _ => Nat.add_le_add
    ((h.re_bound M i.1 i.2.1 i.2.2).read_spec (r+1)).2
    ((h.im_bound M i.1 i.2.1 i.2.2).read_spec (r+1)).2).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (input_count σ L d)

def retainedCore (o : Service σ L d) (q : Header) (R : Finset (Site L))
    (seed : ↥R → Fin (2^q.b)) : (↥R → Bool) × ℕ :=
  let W := digitsIn L d q.r q.b
  let p := stage (o.gates q.r q.gateRequest)
  let y := bitRetain W p.1 R q.history q.b seed
  (y.1, p.2 * opCost W + y.2)

def configuredSeed (q : Header) (hq : q = header L d K M) (R : Finset (Site L))
    (seed : KeptTape R M) : ↥R → Fin (2^q.b) := by
  subst q
  exact seed

def retained (o : Service σ L d) (K M : ℕ) (R : Finset (Site L)) (seed : KeptTape R M) :=
  o.retainedCore (configure L d K M).1 R
    (configuredSeed _ (configure_spec L d K M).1 R seed)

def drawRetained (o : Service σ L d) (K M : ℕ) (R : Finset (Site L))
    (seed : KeptTape R M) : ↥R → Bool :=
  (o.retained K M R seed).1

theorem Entries.retained_eq (h : o.Entries U T j) (K M : ℕ) (R : Finset (Site L))
    (seed : KeptTape R M) :
    o.retained K M R seed =
      kept (allowance d T j (L*L) M) K M (o.transcript M) R seed := by
  have hc (q : Header) (hq : q = header L d K M) :
      o.retainedCore q R (configuredSeed q hq R seed) =
        kept (allowance d T j (L*L) M) K M (o.transcript M) R seed := by
    subst q
    simp only [retainedCore,configuredSeed,header,h.gates_eq,kept]
  exact hc _ (configure_spec L d K M).1

def timeRetained (o : Service σ L d) (K M : ℕ) (R : Finset (Site L))
    (seed : KeptTape R M) : ℕ :=
  let p := configure L d K M
  p.2 + R.card * p.1.b + o.gateTime p.1.r p.1.gateRequest + (o.retained K M R seed).2

theorem Entries.timeRetained_le (h : o.Entries U T j) (K M : ℕ) (R : Finset (Site L))
    (seed : KeptTape R M) :
    o.timeRetained K M R seed ≤ totalBudget d K (allowance d T j (L*L) M) (L*L) M := by
  have ht := card_le_univ R
  rw [show Fintype.card (Site L) = L*L by simp [Site]] at ht
  have hb : R.card * bits (L*L) M ≤ randomBits (L*L) M :=
    Nat.mul_le_mul_right _ (show R.card ≤ 2*(L*L) by omega)
  simp only [timeRetained,(configure_spec L d K M).1,header,h.retained_eq]
  exact Nat.add_le_add
    ((Nat.add_le_add (Nat.add_le_add (configure_cost _ _ _ _ _) hb)
      (h.gateTime_le M)).trans (Nat.le_add_right _ _))
    ((stage_and_retain (h.available M).answers R (rows_le L K M) seed).trans
      (costAt_bound _ _ _ _))

noncomputable def retainedLaw (o : Service σ L d) (K M : ℕ) (R : Finset (Site L))
    (x : ↥R → Bool) : ℝ :=
  ((univ.filter fun seed : KeptTape R M => o.drawRetained K M R seed = x).card : ℝ) /
    Fintype.card (KeptTape R M)

theorem Entries.retainedLaw_eq (h : o.Entries U T j) (K M : ℕ) (R : Finset (Site L)) :
    o.retainedLaw K M R =
      keptLaw (allowance d T j (L*L) M) K M (o.transcript M) R := by
  funext x
  simp only [retainedLaw,drawRetained,h.retained_eq,keptLaw]

def RegularEntries (o : Ensemble σ L d → Service σ L d) : Prop :=
  ∀ k a b q p, Measurable (fun X => ((o X).entry k a b q p).data)

theorem RegularEntries.measurable {o : Ensemble σ L d → Service σ L d}
    (h : RegularEntries o) (M : ℕ) :
    Measurable (fun X => (o X).transcript M) := by
  refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun a =>
    measurable_pi_lambda _ fun b => ?_
  exact (h k a b false _).prodMk (h k a b true _)

noncomputable def loss (o : Service σ L d) (K M : ℕ) (S : Finset (Site L))
    (X : Ensemble σ L d) : ℝ :=
  tv (marginalDist (born σ L d (embed X)) (univ \ S))
    (o.retainedLaw K M (univ \ S))

theorem Entries.loss_eq {X : Ensemble σ L d} (h : o.Entries (embed X) T j)
    (K M : ℕ) (S : Finset (Site L)) :
    o.loss K M S X =
      keptError (allowance d T j (L*L) M) K M S X (o.transcript M) := by
  rw [loss,h.retainedLaw_eq]
  rfl

end Paper.CyclePrecision.Service
