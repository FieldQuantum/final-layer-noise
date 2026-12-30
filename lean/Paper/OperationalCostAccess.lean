import Paper.OperationalCostSampler
import Paper.RouteCostModel
import Paper.RotationTableCycleCache

/-!
# One cache load for both values and charges

Each pair of scalar reads produces one cached matrix element and its
charge. The sampler reads the values from that array. The charge sum
also reads the array, so inspecting it needs no second oracle pass.
The public control word supplies the precisions to the direct loop.
-/

set_option autoImplicit false
namespace Paper.OperationalCost
open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.TensorCost Paper.ReadoutSeeds
open Paper.OracleInput (Header configure configure_spec header randomBits)
open Paper.CycleEffectTable (MatrixCache gateInput gateCharge)

variable {σ : ℕ → Fin 4} {L d K M b : ℕ}

/-- The two calls in a cell share their replies between the output
coordinates and the counter. Repeated physical gates use distinct k. -/
def matrix (o : Service σ L d) (r p : ℕ) : MatrixCache σ L d :=
  Vector.ofFn fun k => Vector.ofFn fun a : Fin 4 => Vector.ofFn fun b : Fin 4 =>
    let i := finProdFinEquiv.symm a
    let j := finProdFinEquiv.symm b
    let x := (o.entry k i j false p).read (r+1)
    let y := (o.entry k i j true p).read (r+1)
    ((x.1,y.1),x.2+y.2)

theorem matrix_eq (o : Service σ L d) (r p : ℕ) :
    gateInput (matrix o r p) = o.gates r p ∧ gateCharge (matrix o r p) = o.gateTime r p := by
  constructor
  · funext k a b
    simp [gateInput,CycleEffectTable.entry,matrix,Service.gates]
  · simp only [gateCharge,CycleEffectTable.entry,matrix,Service.gateTime,Fintype.sum_prod_type,
      Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

/-- Assemble handles to the loaded coordinates in schedule order. -/
def load (o : Service σ L d) (r p : ℕ) : (Table L × ℕ) × ℕ :=
  let c := matrix o r p
  let z := OracleInput.assemble (layout σ L d)
    ((List.finRange (edges σ L d).length).map (gateInput c))
  ((z.1,z.2 + 256*((L*L+1)*(d+1) + (edges σ L d).length)),gateCharge c)

theorem load_eq (o : Service σ L d) (r p : ℕ) :
    load o r p = (stage (o.gates r p),o.gateTime r p) := by
  simp only [load,(matrix_eq o r p).1,(matrix_eq o r p).2,stage,fetch_cache]

private theorem load_price {a b : ℕ} (h : a ≤ 3*b) (k t : ℕ) :
    k+t+a ≤ 3*(t+b+k) := by omega

def core (o : Service σ L d) (q : Header) (w g : ℕ) (s : Seed L q.b) :
    (Site L → Bool) × ℕ :=
  let W := digitsIn L d q.r q.b
  let t := load o q.r q.gateRequest
  let y := machine W t.1.1 w g q.fair s
  (y.1,t.2 + t.1.2*opCost W + y.2)

theorem core_simulates (o : Service σ L d) (q : Header) (w g : ℕ) (s : Seed L q.b) :
    Simulates (core o q w g s)
      (pay (CycleColumns.bitFromInput q.r (o.gates q.r q.gateRequest) w g q.fair s)
        (o.gateTime q.r q.gateRequest)) := by
  have h := machine_simulates (digitsIn L d q.r q.b) (stage (o.gates q.r q.gateRequest)).1
    w g q.fair s
  simp only [Simulates,core,load_eq,pay,CycleColumns.bitFromInput]
  exact ⟨h.1,load_price h.2 _ _⟩

def asTape (q : Header) (hq : q = header L d K M) (s : Tape L M) : Seed L q.b := by
  subst q
  exact s

/-- The width override is an integer. With no override the program
uses the width returned by the charged binary configuration routine. -/
def run (o : Service σ L d) (K M : ℕ) (override : Option ℕ) (s : Tape L M) :
    (Site L → Bool) × ℕ :=
  let u := o.control K M
  let q := u.1
  let y := core o q (override.getD q.history) u.2.1 (asTape q (o.header_eq K M) s)
  (y.1,u.2.2.1 + 2*q.n*q.b + u.2.2.2 + y.2)

private theorem run_price {α : Type} {a b : α × ℕ} {c : ℕ}
    (h : Simulates a (pay b c)) (j k : ℕ) :
    Simulates (a.1,j+k+a.2) (b.1,j+c+k+b.2) := by
  refine ⟨h.1,?_⟩
  have hh : a.2 ≤ 3*(b.2+c) := h.2
  dsimp
  omega

private theorem run_compare (o : Service σ L d) (K M : ℕ) (override : Option ℕ)
    (s : Tape L M) :
    let u := o.control K M
    let q := u.1
    let y := CycleColumns.bitFromInput q.r (o.gates q.r q.gateRequest)
      (override.getD q.history) u.2.1 q.fair s
    Simulates (run o K M override s)
      (y.1,u.2.2.1 + randomBits (L*L) M + o.gateTime q.r q.gateRequest + u.2.2.2 + y.2) := by
  have h (q : Header) (hq : q = header L d K M) :
      let u := o.control K M
      let z := core o q (override.getD q.history) u.2.1 (asTape q hq s)
      let y := CycleColumns.bitFromInput q.r (o.gates q.r q.gateRequest)
        (override.getD q.history) u.2.1 q.fair s
      Simulates (z.1,u.2.2.1 + 2*q.n*q.b + u.2.2.2 + z.2)
        (y.1,u.2.2.1 + randomBits (L*L) M + o.gateTime q.r q.gateRequest + u.2.2.2 + y.2) := by
    subst q
    intro u z y
    have hc := core_simulates o (header L d K M) (override.getD (header L d K M).history)
      u.2.1 s
    exact run_price hc (u.2.2.1 + randomBits (L*L) M) u.2.2.2
  exact h _ (o.header_eq K M)

theorem run_simulates (o : Service σ L d) (K M : ℕ) (s : Tape L M) :
    Simulates (run o K M none s) (o.draw K M s,o.time K M s) :=
  run_compare o K M none s

theorem supplied_simulates (o : Service σ L d) (w M : ℕ) (s : Tape L M) :
    Simulates (run o 0 M (some w) s)
      ((Methods.invokeWidth o w M s).1,Methods.timeWidth o w M s) :=
  run_compare o 0 M (some w) s

def keepCore (o : Service σ L d) (q : Header) (T : Finset (Site L))
    (s : ↥T → Fin (2^q.b)) : (↥T → Bool) × ℕ :=
  let W := digitsIn L d q.r q.b
  let t := load o q.r q.gateRequest
  let y := retained W t.1.1 T q.history q.b s
  (y.1,t.2 + t.1.2*opCost W + y.2)

theorem keepCore_simulates (o : Service σ L d) (q : Header) (T : Finset (Site L))
    (s : ↥T → Fin (2^q.b)) :
    Simulates (keepCore o q T s)
      (pay (o.retainedCore q T s) (o.gateTime q.r q.gateRequest)) := by
  have h := retained_simulates (digitsIn L d q.r q.b) (stage (o.gates q.r q.gateRequest)).1
    T q.history q.b s
  simp only [Simulates,keepCore,load_eq,pay,Service.retainedCore]
  exact ⟨h.1,load_price h.2 _ _⟩

/-- No call to the rate service in this entry point. -/
def keep (o : Service σ L d) (K M : ℕ) (T : Finset (Site L)) (s : KeptTape T M) :
    (↥T → Bool) × ℕ :=
  let p := configure L d K M
  let y := keepCore o p.1 T (Service.configuredSeed p.1 (configure_spec L d K M).1 T s)
  (y.1,p.2 + T.card*p.1.b + y.2)

private theorem keep_price {a b c : ℕ} (h : a ≤ 3*(b+c)) (j : ℕ) :
    j+a ≤ 3*(j+c+b) := by omega

theorem keep_simulates (o : Service σ L d) (K M : ℕ) (T : Finset (Site L))
    (s : KeptTape T M) :
    Simulates (keep o K M T s) (o.drawRetained K M T s,o.timeRetained K M T s) := by
  have hh := keepCore_simulates o (configure L d K M).1 T
    (Service.configuredSeed _ (configure_spec L d K M).1 T s)
  exact ⟨hh.1,keep_price hh.2 _⟩

end Paper.OperationalCost
