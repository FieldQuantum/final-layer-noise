import Paper.OperationalCostAccess

/-!
# Removing service metadata from the output

For an individual tape the output factors through a finite table of
dyadics and, for the filled string, one extra dyadic. The only condition
is that the lengths at those addresses cover the data. No oracle charge,
upper bound on the lengths, exact gate or accuracy promise is needed
for this equality. The priced algorithm remains `run` or `keep`.
-/

set_option autoImplicit false
namespace Paper.OperationalCost
open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.TensorCost
open Paper.OracleInput (Header Encoded Dyad header configure_spec
  gateBits bits threshold bootWidth quantize adapt_spec encodeReply)
open Paper.RouteCostModel (Component reply)

variable {σ : ℕ → Fin 4} {L d K M T j : ℕ} {o : Service σ L d}

def framed (a : Reply) : Prop := Encoded a.digits a.data

private theorem read_eq {a : Reply} (h : framed a) (r : ℕ) :
    (a.read r).1 = quantize r a.data := (adapt_spec h r).1

theorem framed_entries {U : Gates σ L d} (ho : o.Entries U T j) (M : ℕ)
    (i : Component σ L d) : framed (reply o M (some i)) := by
  rcases i with ⟨⟨k,a,b⟩,_|_⟩
  · exact (ho.re k a b _).encoded
  · exact (ho.im k a b _).encoded

private theorem cache_eq (h : ∀ i : Component σ L d, framed (reply o M (some i))) :
    o.gates (gateBits L d M) (gateBits L d M+2) =
      (fun k => encodeReply (gateBits L d M) (o.transcript M k)) := by
  funext k a b
  have hh (t : Bool) :
      let z := o.entry k a b t (gateBits L d M+2)
      (z.read (gateBits L d M+1)).1 = quantize (gateBits L d M+1) z.data :=
    read_eq (h ((k,a,b),t)) (gateBits L d M+1)
  exact Prod.ext (hh false) (hh true)

/-- Finite input to the direct sampler with both width rules. -/
def fullData (z : Raw σ L d) (x : Dyad) (K M : ℕ) (override : Option ℕ) (s : Tape L M) :=
  let q := header L d K M
  let table := stage (σ := σ) (L := L) (d := d) (fun k => encodeReply q.r (z k))
  let g := threshold (bootWidth L d K M) (quantize q.b x) q.limit
  (machine (digitsIn L d q.r q.b) table.1 (override.getD q.history) g.1 q.fair s).1

/-- The raw component data suffice even if their framing or charges
depend on information unavailable to the sampler. -/
theorem run_data (h : ∀ i : Component σ L d, framed (reply o M (some i)))
    (hx : framed (reply o M none)) (K : ℕ) (override : Option ℕ) (s : Tape L M) :
    (run o K M override s).1 =
      fullData (o.transcript M) (o.scalar M) K M override s := by
  have hx' : (RouteCostModel.read o M none).1 =
      quantize (bits (L*L) M) (o.scalar M) := read_eq hx (bits (L*L) M)
  have ht (q : Header) (hq : q = header L d K M) :
      (core o q (override.getD q.history) (o.control K M).2.1 (asTape q hq s)).1 =
        fullData (o.transcript M) (o.scalar M) K M override s := by
    subst q
    simp only [core,load_eq,fullData,asTape,header,cache_eq h,
      RouteCostModel.threshold_value,hx']
  exact ht _ (o.header_eq K M)

/-- The retained sampler has no rate input. -/
def keptData (z : Raw σ L d) (K M : ℕ) (S : Finset (Site L)) (s : KeptTape S M) :=
  let q := header L d K M
  let table := stage (σ := σ) (L := L) (d := d) (fun k => encodeReply q.r (z k))
  (retained (digitsIn L d q.r q.b) table.1 S q.history q.b s).1

theorem keep_data (h : ∀ i : Component σ L d, framed (reply o M (some i)))
    (K : ℕ) (S : Finset (Site L)) (s : KeptTape S M) :
    (keep o K M S s).1 = keptData (o.transcript M) K M S s := by
  have ht (q : Header) (hq : q = header L d K M) :
      (keepCore o q S (Service.configuredSeed q hq S s)).1 =
        keptData (o.transcript M) K M S s := by
    subst q
    simp only [keepCore,Service.configuredSeed,load_eq,keptData,header,cache_eq h]
  exact ht _ (configure_spec L d K M).1

end Paper.OperationalCost
