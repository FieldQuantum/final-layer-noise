import Paper.ReleaseInterference

/-!
# Executable tests with actual two-qubit gates

The four-site square has two horizontal gates in its first layer.
The first matching flips both bits of each pair. Later gates are
identities. The all-zero input must yield four ones at noise zero.
When all sites are replaced, the filler must use the specified tape.

An additional test at half replacement probability compares a single
Hadamard layer with two layers on the same four sites. The theorems
ReleaseExamples.draw and ReleaseInterference.draw prove equality of the
reference and finite sampler on these SU(4) inputs, for every tape.
These fixed test parameters exercise the implementation. The depth-
dependent constants in the sampling theorem are existential.
-/
set_option autoImplicit false
open Paper.Circuit Paper.CycleCircuit Paper.ReleaseUniform
open Paper.CyclePrecision (Tape)
open Paper.OracleInput (bits)

private def order (t : ℕ) : Fin 4 := ⟨t % 4, Nat.mod_lt _ (by decide)⟩

private def tape (M : ℕ) (output : Site 2 → Bool) : Tape 2 M :=
  (fun _ => ⟨0,by positivity⟩, fun i =>
    if output i then ⟨2^(bits (2*2) M)-1, Nat.sub_lt (by positivity) one_pos⟩
    else ⟨0,by positivity⟩)

private def trial (d : ℕ) (full high coin : Bool) : IO Unit := do
  let w := fun i : Fin 2 => if i.val == 0 then true else high
  let p := prepare 2 w ⟨0,by simp [pad,w]⟩
  let flip := fun k : Index order 2 d => decide (k.val < 2)
  let y := Paper.ReleaseExamples.tables flip full p.M
  let diagonal := fun i : Site 2 => decide (i.1 = i.2)
  let s := (tape p.M (fun _ => false),coin,tape 4 diagonal,tape 4 (fun i => !diagonal i))
  let z := Paper.ReleaseReference.draw 0 0 1 4 p y s
  for i in List.finRange 2 do
    for j in List.finRange 2 do
      let e := if high && !coin then !diagonal (i,j)
               else if full then high && diagonal (i,j)
               else true
      unless z (i,j) == e do
        throw <| IO.userError s!"Depth {d}, replacement {full}, prefix {high}, coin {coin}, site {(i,j)}"

/-- The last ticket below the midpoint and the first ticket above or at it. -/
private def edge (M : ℕ) (upper : Bool) : Fin (2 ^ bits (2*2) M) :=
  let r := 2 ^ (bits (2*2) M - 1)
  ⟨if upper then r else r-1, by
    have h : 0 < bits (2*2) M := Paper.OracleInput.bits_pos _ _
    have hr : r < 2^bits (2*2) M := Nat.pow_lt_pow_right (by decide) (by omega)
    split
    · exact hr
    · exact lt_of_le_of_lt (Nat.sub_le r 1) hr⟩

/-- The first horizontal matching alone prepares a flat distribution.
Adding the vertical matching applies H twice at every site, returning
the state to zero. Lost sites ignore that cancellation. -/
private def interference (cancel : Bool) (pattern : ℕ) : IO Unit := do
  let w := fun i : Fin 2 => decide (i.val = 0)
  let p := prepare 2 w ⟨0,by simp [pad,w]⟩
  let active := fun k : Index order 2 4 => cancel || decide (k.val < 2)
  let y := Paper.ReleaseInterference.tables active p.M
  let lost := fun i : Site 2 => pattern.testBit (2*i.1.val + i.2.val)
  let requested := fun i : Site 2 => decide (i.1 = i.2) != pattern.testBit 0
  let u : Tape 2 p.M :=
    (fun i => edge p.M (!lost i), fun i => edge p.M (requested i))
  let v := tape 4 (fun _ => false)
  let z := Paper.ReleaseReference.draw 0 0 1 4 p y (u,false,v,v)
  for i in List.finRange 2 do
    for j in List.finRange 2 do
      let expected := requested (i,j) && (!cancel || lost (i,j))
      unless z (i,j) == expected do
        throw <| IO.userError s!"Interference {cancel}, mask {pattern}, site {(i,j)}"

def main : IO Unit := do
  unless (edges order 2 550).length == 550 do throw <| IO.userError "Wrong depth-550 schedule"
  for full in [false,true] do
    for high in [false,true] do
      for coin in [false,true] do trial 4 full high coin
  IO.println "Four-site reference passed 8 branch combinations at depth 4."
  for cancel in [false,true] do
    for pattern in List.range 16 do interference cancel pattern
  IO.println "Signed Hadamard pairs passed all 16 masks with and without cancellation."
  trial 550 true true true
  trial 550 false false false
  IO.println "Four-site reference passed full replacement and retention at depth 550."
