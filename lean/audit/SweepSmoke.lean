import Paper.SeedSampler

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

def main : IO Unit := do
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
