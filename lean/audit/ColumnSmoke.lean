import Paper.Seeded.ColumnProgram
import Paper.Seeded.ColumnSweep
import Paper.Seeded.ColumnReadout
import Paper.Seeded.ColumnArithmetic

/-!
# Executable checks of the column algorithm

On a 2 × 2 grid the first gate crosses the middle cut and the second
acts vertically in the last column. There is a single slot per column.
The two paths ending at b=c=0 have amplitudes +2 and −2. For bc in
lexicographic order the resulting signed amplitudes are 0,4,2,−2.
The direct global enumeration is used only as an independent test oracle.
-/

set_option autoImplicit false
open Paper.Seeded Paper.Seeded.IntegerQuery Paper.Seeded.GatePrecision Paper.Seeded.Circuit

private def a : Site 2 := (0,0)
private def b : Site 2 := (0,1)
private def c : Site 2 := (1,1)

private def start : Code := fun y x =>
  if x ≠ (0,0) ∨ y.1 ≠ 0 then (0,0)
  else if y.2 = 0 then (1,-1) else (-1,-1)

private def finish : Code := fun y x =>
  if x.2 ≠ 0 then (0,0)
  else if x.1 = 0 then
    if y = (1,1) then (0,0) else (1,1)
  else if y = (1,0) then (0,0)
  else if y = (0,1) then (-1,1) else (1,-1)

private def gates : List (WordGate 2) := [(a,b,start),(b,c,finish)]

private def event (H : ℕ) (gs : List (WordGate 2)) (A : Finset (Site 2)) (s : Bool)
    (expected : ℕ) : IO Unit := do
  let r := ColumnContract.run H 7 gs A b (fun _ => false) s
  let ref := numerator gs A b (fun _ => false) s
  unless ref == expected && r.val.re == (ref : ℤ) && r.val.im == 0 &&
      r.ops == ColumnDP.work (16^H) 2 7 && ref ≤ r.peak do
    throw <| IO.userError s!"column event failed, expected {expected}, enumeration {ref}, DP ({r.val.re},{r.val.im})"

private def draws (H : ℕ) (gs : List (WordGate 2)) (A : Finset (Site 2))
    (record : Bool) : IO Unit := do
  for seed in List.finRange 2 do
    let r := ColumnSchedule.draw (b := 1) 2 H gs A b (fun _ => record) seed
    let ref := IntegerQuery.draw gs A b (fun _ => record) 1 seed
    unless r.val == ref && r.val == (seed.val == 1) &&
        decide (r.ops ≤ ColumnSchedule.drawOps 2 2 H) do
      throw <| IO.userError s!"column draw failed at {H} slots and seed {seed}"

private def readout : IO Unit := do
  let F : ColumnReadout.Draw 2 1 := ColumnSweep.retained [] 0 0 1
  let maskWords : ColumnReadout.Words 2 1 := fun i => if i = a then 0 else 1
  let y := ColumnReadout.sample 1 1 F maskWords (fun _ => 1) (fun _ => 1)
  unless y a && !(y b) && !(y c) && !(y (1,0)) do
    throw <| IO.userError "empty circuit with one replaced bit failed"

private def signed : IO Unit := do
  for i in List.range 17 do
    for j in List.range 17 do
      let x := (i:ℤ) - 8
      let y := (j:ℤ) - 8
      let plus := BinaryCost.add 3 x y
      let minus := BinaryCost.sub 3 x y
      let times := BinaryCost.mul 3 x y
      let lt := BinaryCost.lt 3 x y
      unless plus.val == x+y && minus.val == x-y && times.val == x*y &&
          lt.val == decide (x < y) && [plus.ops,minus.ops,times.ops,lt.ops].all
            (fun t => decide (t ≤ BinaryCost.budget 3)) do
        throw <| IO.userError s!"signed primitive failed at {x}, {y}"

-- Run the end-to-end bit sampler on an empty circuit. Here b = 6.
-- One site is erased, all retained sites measure zero and the fill bit is one.
private def binary : IO Unit := do
  let maskWords : ColumnReadout.Words 2 6 := fun i => if i = a then 0 else 63
  let z : ColumnReadout.Seeds 2 6 := (maskWords,fun _ => 31,fun _ => 63)
  let toWord := fun x : Fin 64 =>
    (⟨x.val % 2^(ColumnParameters.bitsInt 2 0), Nat.mod_lt _ (by positivity)⟩ :
      Fin (2^(ColumnParameters.bitsInt 2 0)))
  let r := ColumnProgram.sample (L := 2) 1 0 0 [] 64
    (toWord ∘ z.1, toWord ∘ z.2.1, toWord ∘ z.2.2)
  let s := ColumnSample.simulate [] 0 2 32 z
  unless r.val a && !(r.val b) && !(r.val c) && !(r.val (1,0)) &&
      (List.finRange 4).all (fun j => r.val (Sampler.rowMajor 2 j) == s.val (Sampler.rowMajor 2 j)) &&
      decide (r.ops ≤ ColumnProgram.control 2 0 1 6 + ColumnBudget.cost 0 0 2 0 2 6) do
    throw <| IO.userError "binary sample, cost or word refinement failed"
  unless ColumnProgram.shiftValue 4 (-3) == -2 && ColumnNoise.clip 6 (-1) == 0 &&
      ColumnNoise.clip 6 66 == 64 do
    throw <| IO.userError "negative shift or threshold clipping failed"

def main : IO Unit := do
  event 0 [] ∅ false 1
  event 0 [] ∅ true 0
  event 1 gates {c} false 0
  event 1 gates {c} true 4
  event 1 gates ∅ false 16
  event 1 gates ∅ true 8
  draws 1 gates ∅ false
  -- Impossible input record forces a zero denominator on both outcomes.
  draws 0 [] {a} true
  readout
  signed
  binary
  IO.println "Column sweep passed 6 events, 4 draws, masked readout, a binary sample and 289 signed input pairs."
