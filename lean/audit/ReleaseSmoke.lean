import Paper.ReleaseSampling

/-!
# Executable check of the finite uniform sampler

Use one site, so there are no gate occurrences, at depth zero.
The two accuracy prefixes can come from the two expansions of 3/4.
With A=1 the auxiliary mask covers the site. The direct and warm
branches use full replacement by default. The optional unmasked run
also contracts the retained site at noise zero. These control constants test
execution and do not stand for the existential constants in the proof.
-/
set_option autoImplicit false
open Paper.Circuit Paper.ReleaseUniform Paper.ReleaseEncoding
open Paper.RouteCostModel (digits)
open Paper.CyclePrecision (Tape)

private def order (t : ℕ) : Fin 4 := ⟨t % 4,Nat.mod_lt _ (by decide)⟩

private def input (M : ℕ) (full : Bool) : Codes order 1 0 M :=
  fun i =>
    let p := digits M i + 1
    encode p (if full then (2:ℤ)^p else 0)

private def tape (M : ℕ) (bit : Bool) : Tape 1 M :=
  (fun _ => ⟨0,by positivity⟩, fun _ =>
    if bit then ⟨2^(Paper.OracleInput.bits 1 M)-1,by
      change 2^(Paper.OracleInput.bits 1 M)-1 < 2^(Paper.OracleInput.bits 1 M)
      exact Nat.sub_lt (by positivity) one_pos⟩
    else ⟨0,by positivity⟩)

def main (args : List String) : IO Unit := do
  let both := args == ["unmasked"]
  unless args.isEmpty || both do throw <| IO.userError "Expected no arguments or unmasked"
  let mut runs := 0
  for p in List.range 10 do
    let r := (2:ℤ)^p
    for x in [-r-1,-r,-1,0,1,r,r+1] do
      unless decode (encode p x) == x do
        throw <| IO.userError s!"Signed conversion failed at precision {p} on {x}"
  for high in [false,true] do
    let w := fun i : Fin 2 => if i.val == 0 then true else high
    let p := prepare 2 w ⟨0,by simp [pad,w]⟩
    unless p.high == high && p.M == 2 do throw <| IO.userError "Wrong control"
    for full in (if both then [false,true] else [true]) do
      let y : Tables order 1 0 p.M := (input p.M full,input 4 full)
      for coin in [false,true] do
        for direct in [false,true] do
          for warm in [false,true] do
            for aux in [false,true] do
              let s := (tape p.M direct,coin,tape 4 warm,tape 4 aux)
              let z := sample 0 0 1 1 p y s
              let expected := if high then (if coin then full && warm else aux) else full && direct
              unless z.1 (0,0) == expected && p.scanCost + p.testCost < z.2 do
                throw <| IO.userError s!"Failed branch {high} at rate {full} and coin {coin}"
              runs := runs + 1
  IO.println s!"Finite inputs passed 70 signed conversions and {runs} three-sweep runs."
