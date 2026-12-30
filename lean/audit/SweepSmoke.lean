import Paper.ReadoutSeeds
import Paper.CycleColumnsDenominator
import Paper.EffectOne
import Paper.RotationTableBits
import Paper.AccuracyScan

/-! Executable regression on a 2 × 2 grid. The top row is a Bell pair, the other
sites are omitted. The code is the integer matrix of (1+i) CNOT (√2 H ⊗ I).
After dividing entries by 2 this differs from the usual Bell circuit by a phase. -/
set_option autoImplicit false
open Paper.IntegerQuery Paper.GatePrecision Paper.Circuit

private def a : Site 2 := (0, 0)
private def b : Site 2 := (0, 1)

private def bell : Code := fun out inp =>
  if out.2 = out.1 + inp.2 then
    if out.1 = 1 ∧ inp.1 = 1 then (-1, -1) else (1, 1)
  else (0, 0)

private def table : List (WordGate 2) := [(a, b, bell)]

private def flipFirst : Code := fun out inp =>
  if out.1 = inp.1 + 1 ∧ out.2 = inp.2 then (1, 0) else (0, 0)

private def cnot : Code := fun out inp =>
  if out.1 = inp.1 ∧ out.2 = inp.1 + inp.2 then (1, 0) else (0, 0)

private def words (k : Fin 16) : Paper.ReadoutSeeds.Words 2 1 :=
  fun i => if k.val.testBit (rank i) then 1 else 0

/-- Compare the raw strings, independently of the probability-law definitions.
With two retained sites the top row copies the first draw. If only the second
is retained its own word supplies the exact uniform Bell marginal. -/
private def checkReadout : IO Unit := do
  for k in List.finRange 16 do
    for j in List.finRange 16 do
      let flags := words k
      let bits := words j
      let result := fun g u => Paper.ReadoutSeeds.simulate [table] 1 g u (flags,bits)
      let x := result 1 1
      let copy := flags a == 1 && flags b == 1
      let y := if copy then bits a else bits b
      unless x a == (bits a == 1) && x b == (y == 1) do
        throw <| IO.userError s!"Top row disagrees at {k}, {j}"
      for i in [(1,0), (1,1)] do
        unless x i == (flags i == 0 && bits i == 1) do
          throw <| IO.userError s!"Bottom row disagrees at {k}, {j}"
      unless result 0 1 b == (bits a == 1) && result 2 0 a && !(result 2 2 b) do
        throw <| IO.userError s!"Threshold endpoint failed at {k}, {j}"

namespace BinarySmoke

open Paper Paper.Circuit Paper.ReadoutSeeds Paper.TensorChain Paper.TensorCost
open Paper.EffectPrecision (RawEffect)
open Finset

def runEpoch (q : ℤ) :=
  let z : RawEffect := ⟨(q,3), (0,0), (0,0), (0,0)⟩
  (List.finRange 4).map fun r =>
    let y := EffectOne.machine 8 2 (fun _ => z) (fun _ => r, fun _ => 0)
    (y.1 (0,0), decide (y.2 ≤ EffectOne.budget 8 2))


def emptyCase (A : Finset (Site 1)) (v s : Bool) :=
  let i : Site 1 := (0,0)
  let x : Site 1 → Bool := fun _ => v
  let ref := IntegerQuery.numerator [] A i x s
  let full := selectedEvent [] A 0 i x s
  let scan := scannedEvent [] A 0 i x s
  let clip := arithmeticEvent [] A 0 i x s
  let comp := bitSelected (digitsIn 1 0 0 2) [] A 0 i x s
  (ref,full.1,scan.1,clip.1,comp.1,decide (scan.2 ≤ full.2),
    decide (comp.2 ≤ full.2 * opCost (width 1 0 0 2)))

def exampleList : Table 2 :=
  [[((0,1),(0,0),fun a b => if b = (0,0) then
      if a = (0,0) then (1,2) else if a = (1,0) then (3,-1) else (0,0)
    else (0,0))]]

def horizontal (s : Bool) :=
  let i : Site 2 := (0,1)
  let x : Site 2 → Bool := fun _ => false
  let t := exampleList
  let ref := IntegerQuery.numerator t.flatten ∅ i x s
  let full := selectedEvent t ∅ 0 i x s
  let clip := arithmeticEvent t ∅ 0 i x s
  (ref,full.1,clip.1,clip.2,decide (clip.2 ≤ (2+2)*dim 0 1 i^5))

def test : IO Unit := do
  for (q,n) in ([(-1,0),(0,0),(2,1),(4,2),(6,3),(8,4),(9,4)] : List (ℤ × ℕ)) do
    let expected := (List.finRange 4).map fun k => (decide (n ≤ k.val), true)
    unless runEpoch q == expected do
      throw <| IO.userError s!"One-site effect at {q}/8"
  let counts := [emptyCase ∅ false false, emptyCase ∅ false true,
                 emptyCase univ true false, emptyCase univ true true]
  unless counts == [(1,1,1,1,1,true,true), (0,0,0,0,0,true,true),
                    (0,0,0,0,0,true,true), (0,0,0,0,0,true,true)] do
    throw <| IO.userError "Empty circuit or contradictory event"
  let tossed := (List.finRange 4).map fun k =>
    (TensorCost.bitToss (digitsIn 1 0 0 2) 2 0 0 k).1
  unless tossed == [false,false,true,true] do
    throw <| IO.userError "Zero denominator did not give a fair bit"
  IO.println "Single-site effects, empty inputs and zero-weight transitions passed."
  -- Direct squared moduli for the nonzero column are five and ten.
  for (s,n) in [(false,5),(true,10)] do
    let (ref,x,y,_,ok) := horizontal s
    unless ok && ref == n && x == n && y == n do
      throw <| IO.userError "Reversed horizontal wires or transfer cost"
  IO.println "Three joint event implementations agreed on reversed horizontal wires."
end BinarySmoke

namespace RotationSmoke

open FinalLayer Paper.Circuit Paper.GatePrecision Paper.RotationTable
def es : List (Site 2 × Site 2) :=
  [((0,0),(0,1)), ((0,0),(1,0)), ((1,0),(1,1)), ((1,1),(1,0))]
def r : ℕ := 2
def z : Fin es.length → Code := fun _ a b => if a = b then (2^(r+11),0) else (0,0)
def w : Site 2 → SingleCode := fun _ a b =>
  if a = b then (0,0) else if a = 0 then (0,-(2^(r+11))) else (0,2^(r+11))
def rotationSmoke (k : Fin 4) (a b : EdgeSpace) := evaluate r es w z k a b

def testRows : List EdgeSpace := [(0,0),(0,1),(1,0),(1,1)]
def pureY (a b : Qubit) : ℤ × ℤ :=
  if a = b then (0,0) else if a = 0 then (0,-1) else (0,1)
def pureI (a b : Qubit) : ℤ × ℤ := if a = b then (1,0) else (0,0)
def expected (k : Fin 4) (a b : EdgeSpace) : ℤ × ℤ :=
  let left := if k = 1 ∨ k = 3 then pureY else pureI
  let right := if k = 0 ∨ k = 3 then pureY else pureI
  let (s,t) := left a.1 b.1
  let (u,v) := right a.2 b.2
  (8*(s*u-t*v),8*(s*v+t*u))
def testAll :=
  (List.finRange 4).flatMap fun k => testRows.flatMap fun a =>
    testRows.map fun b =>
      let out := rotationSmoke k a b
      (decide (out.1 = expected k a b), out.2)

def test : IO Unit := do
  let rows := testAll
  unless rows.length == 64 && rows.all Prod.fst &&
    (rows.map Prod.snd).sum ≤ bitBudget r 2 4 do
    throw <| IO.userError "Absorbed Y rotation, repeated wires or bit bound"
  unless [-9,-8,-7,7,8].map (nearest 8) == [-1,0,0,0,1] do
    throw <| IO.userError "Signed rounding at a tie"
  IO.println "Last-touch rotations passed all 64 entries and signed rounding ties."
end RotationSmoke

def main : IO Unit := do
  -- Both complete expansions of 1/2, and long runs of leading zeros.
  for k in List.range 65 do
    let low (i : ℕ) := decide (k = i)
    let high (i : ℕ) := decide (k < i)
    let x := Paper.AccuracyInput.read low ⟨k, by simp [low]⟩
    let y := Paper.AccuracyInput.read high ⟨k+1, by simp [high]⟩
    unless x.1 == 2^(k+1) && y.1 == 2^(k+2) &&
        x.2 ≤ 40*(x.1+1)^2 && y.2 ≤ 40*(y.1+1)^2 do
      throw <| IO.userError s!"Failed to read binary tolerance at {k}"
  IO.println "Both expansions passed at 65 dyadic tolerances."
  let T : Finset (Site 2) := {a,b}
  let B := fun i : Site 2 => if i = b then ({a} : Finset (Site 2)) else ∅
  for u in List.finRange 2 do
    for v in List.finRange 2 do
      let seed := fun i : ↥T => if i.val = a then u else v
      let x := sweep (b := 1) T B (fun _ => table) seed 4
      unless x a == (u.val == 1) && x b == x a && !(x (1,0)) && !(x (1,1)) do
        throw <| IO.userError s!"Bell sweep failed for seeds {u}, {v}"
  let single : Finset (Site 2) := {b}
  for u in List.finRange 2 do
    let x := sweep (b := 1) single (fun _ => ∅) (fun _ => table) (fun _ => u) 4
    unless !(x a) && x b == (u.val == 1) do
      throw <| IO.userError s!"Retained marginal failed for seed {u}"
  IO.println "Integer sweep passed all four joint seeds and both marginal seeds."
  checkReadout
  -- Repeated occurrences of the same wire pair must retain their order.
  let first : Paper.ReadoutSeeds.Table 2 := [[(a, b, flipFirst)], [(a, b, cnot)]]
  let seed := (words 0, words 0)
  let x := Paper.ReadoutSeeds.simulate first 1 0 1 seed
  let y := Paper.ReadoutSeeds.simulate (first ++ [[(a, b, cnot)]]) 1 0 1 seed
  unless x a && x b && y a && !(y b) do
    throw <| IO.userError "Repeated wire pair was omitted or reordered"
  IO.println "Full readout passed 256 seed pairs and threshold endpoints."
  IO.println "Repeated wire pair passed in both circuits."
  BinarySmoke.test
  RotationSmoke.test
