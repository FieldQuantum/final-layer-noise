import Paper.ReleaseSampling

/-!
# Evaluating the existing sampler with short mask comparisons

At depth 550 the conservative word bound can be millions of bits even on
one site. The interpreter can run out of stack while comparing two small
integers padded to that width. The lemmas for comparisons already prove
what their answer is when both operands fit. Reuse those lemmas without
changing the sweep, recorded charge or the sampler in the theorem.

This is an evaluator for a pair (output, charged work). The second
component still measures the original bit program. The theorem below
does not equate the interpreter's wall time with that charge.
-/

set_option autoImplicit false
namespace Paper.ReleaseEvaluation
open Finset Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.TensorCost Paper.ReadoutSeeds
open Paper.OracleInput (Header configure configure_spec lookup maskCost)
open Paper.OperationalCost (asTape sweep)
open Paper.NewBranch (table)
open Paper.ReleaseEncoding (Tables)
open Paper.ReleaseUniform (Plan)
open Paper.UniformAccuracy (FullTape)
variable {σ : ℕ → Fin 4} {L d b : ℕ}

def machine (W : ℕ) (ls : Table L) (w g u : ℕ) (s : Seed L b) : (Site L → Bool) × ℕ :=
  if b < W ∧ g ≤ 2^b ∧ u ≤ 2^b then
    let S := mask g s.1
    let v := sweep W ls (univ \ S) w (fun i => s.2 i.val)
    (lookup (OracleInput.finish S u s.2 v.1), v.2 + maskCost L*opCost W)
  else OperationalCost.machine W ls w g u s

theorem machine_eq (W : ℕ) (ls : Table L) (w g u : ℕ) (s : Seed L b) :
    machine W ls w g u s = OperationalCost.machine W ls w g u s := by
  unfold machine
  split
  · next h =>
      unfold OperationalCost.machine
      rw [bitMask_eq s.1 h.2.1 h.1]
      simp only [bitFinish_eq _ _ _ h.2.2 h.1]
  · rfl

def core (o : Service σ L d) (q : Header) (w g : ℕ) (s : Seed L q.b) :
    (Site L → Bool) × ℕ :=
  let W := digitsIn L d q.r q.b
  let t := OperationalCost.load o q.r q.gateRequest
  let y := machine W t.1.1 w g q.fair s
  (y.1,t.2 + t.1.2*opCost W + y.2)

theorem core_eq (o : Service σ L d) (q : Header) (w g : ℕ) (s : Seed L q.b) :
    core o q w g s = OperationalCost.core o q w g s := by
  simp only [core,machine_eq,OperationalCost.core]

def direct (o : Service σ L d) (K M : ℕ) (s : Tape L M) : (Site L → Bool) × ℕ :=
  let u := o.control K M
  let q := u.1
  let y := core o q q.history u.2.1 (asTape q (o.header_eq K M) s)
  (y.1,u.2.2.1 + 2*q.n*q.b + u.2.2.2 + y.2)

theorem direct_eq (o : Service σ L d) (K M : ℕ) (s : Tape L M) :
    direct o K M s = OperationalCost.run o K M none s := by
  simp only [direct,core_eq,OperationalCost.run,Option.getD]

def auxiliary (o : Service σ L d) (K M A : ℕ) (s : Tape L M) : (Site L → Bool) × ℕ :=
  let p := configure L d K M
  let q := p.1
  let t := NewBasicTicket.ticket A q.n M
  let y := core o q q.history t.1 (asTape q (configure_spec L d K M).1 s)
  (y.1,p.2 + 2*q.n*q.b + y.2 + t.2)

theorem auxiliary_eq (o : Service σ L d) (K M A : ℕ) (s : Tape L M) :
    auxiliary o K M A s = NewSquareTicket.run o K M A s := by
  simp only [auxiliary,core_eq,NewSquareTicket.run]

def evaluate (T j K A : ℕ) (p : Plan) (y : Tables σ L d p.M) (s : FullTape L p.M) :
    (Site L → Bool) × ℕ :=
  let z := ReleaseEncoding.load T j y
  let f := direct (table z.1) K p.M s.1
  let g := direct (table z.2) K 4 s.2.2.1
  let a := auxiliary (table z.2) K 4 A s.2.2.2
  (if p.high then (if s.2.1 then g.1 else a.1) else f.1,
    p.testCost + (p.scanCost + f.2) + (g.2 + a.2 + 1) + 1)

/-- Exact pointwise equality of both outputs, even for arbitrary words
and plans, with no hypotheses on their accuracy or on the noise. -/
theorem evaluate_eq (T j K A : ℕ) (p : Plan) (y : Tables σ L d p.M) (s : FullTape L p.M) :
    evaluate T j K A p y s = ReleaseEncoding.sample T j K A p y s := by
  simp only [evaluate,direct_eq,auxiliary_eq,ReleaseEncoding.sample,ReleaseUniform.run,
    NewBranch.sample,UniformAccuracy.blend]

end Paper.ReleaseEvaluation
