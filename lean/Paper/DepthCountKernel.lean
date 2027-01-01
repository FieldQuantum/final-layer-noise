/-!
# Integer evaluator for the contour automaton of SM S11

This module contains only elementary integer arithmetic. The correctness
proofs relate it to nonbacktracking walks, and the finite certificates
compare its outputs with explicit integers by kernel reduction.

For a fixed tangential displacement variable a/b the entire row of the
walk recurrence is a Laurent polynomial in signed area. It is evaluated
at a large power of two, so the high coefficients can be read together.
For loops we fold a walk at its midpoint and correct for reversals at
the join. Homogeneous interpolation in a,b recovers displacement zero.
-/
set_option autoImplicit false

namespace Paper.DepthCount

/-- The tangential direction is horizontal unless the axes are rotated. -/
structure Mode where
  rotated : Bool
  odd : Bool
  deriving DecidableEq

namespace Mode

def tangential (P : Mode) (y : Int) : Bool :=
  !P.rotated || decide (y % 2 = P.odd.toNat)

def normal (P : Mode) (m : Nat) (y : Int) : Bool :=
  P.rotated || decide (((m : Int) + y) % 2 = P.odd.toNat)

def degree (P : Mode) (m : Nat) (y : Int) : Nat :=
  2 * (P.tangential y).toNat + 2 * (P.normal m y).toNat

end Mode

namespace Kernel

def horizontal : Mode := ⟨false,false⟩

def offset (n : Nat) : Nat := n*n/4

def bits : Nat := 280

def shift (z : Nat) (j : Int) : Nat :=
  if 0 ≤ j then z <<< (bits * j.toNat) else z >>> (bits * (-j).toNat)

def oddRow (y : Int) : Bool := decide (y % 2 = 1)

def vertical (a b : Nat) (y : Int) : Nat := if oddRow y then a else b

def pair (a b z : Nat) (y : Int) : Nat :=
  if 0 ≤ y then a*z + ((b*z) <<< (bits * (2*y.natAbs)))
  else ((a*z) <<< (bits * (2*y.natAbs))) + b*z

def choices (P : Mode) (m : Nat) (y : Int) : Nat :=
  P.degree m y - (if 2 < m then 1 else 0)

def update (P : Mode) (a b m : Nat) (prev prev₂ : Int → Nat) (y : Int) : Nat :=
  let d := offset m - offset (m-1)
  let e := offset m - offset (m-2)
  let t := if P.tangential y then shift (pair a b (prev y) y) ((d : Int) - y.natAbs) else 0
  let v := if P.normal m y then
    (vertical a b y * (prev (y-1) + prev (y+1))) <<< (bits*d) else 0
  t + v - ((choices P m y * a * b * prev₂ y) <<< (bits*e))

/-- Force the row index into constructor form to share equal subproblems. -/
def atIndex (y : Int) (f : Int → Nat) : Nat :=
  match y with
  | .ofNat 0 => f 0
  | .ofNat (n+1) => f (.ofNat (n+1))
  | .negSucc 0 => f (.negSucc 0)
  | .negSucc (n+1) => f (.negSucc (n+1))

def row (P : Mode) (a b : Nat) : Nat → Int → Nat
  | 0, y => if y = 0 then 1 else 0
  | 1, y => atIndex y fun i => update P a b 1 (row P a b 0) (fun _ => 0) i
  | n+2, y => atIndex y fun i =>
      if n+2 < i.natAbs then 0 else
        update P a b (n+2) (row P a b (n+1)) (row P a b n) i

def accum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => accum f n + f n

def square (a b n : Nat) (y : Int) : Nat :=
  let z := row horizontal a b n y
  z*z

def squares (a b n p : Nat) : Nat :=
  accum (fun i => square a b n ((p : Int) + 2*i - n)) (n+1-p)

def aligned (a b n : Nat) : Nat :=
  (if n % 2 = 0 then a else b) * squares a b n 0

def total (a b n : Nat) : Nat :=
  aligned a b n + (if n % 2 = 0 then b else a) * squares a b n 1

/-- Extra terms in a folded walk for a reversal at the splice. -/
def reversal (a b : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 4*a*a*b
  | n+2 =>
    let z := a*b*(2*aligned a b (n+1) + reversal a b (n+1))
    z <<< (bits * (2*offset (n+2) - 2*offset (n+1)))

def loop (a b n : Nat) : Nat := (total a b n - reversal a b n) / a

def tangent (P : Mode) : Nat → Nat
  | 0 => 0
  | n+1 => if P.tangential 0 then
      (2*row P 1 1 n 0 - tangent P n) <<< (bits*(offset (n+1)-offset n)) else 0

def arc (P : Mode) (m : Nat) : Nat := row P 1 1 m 0 - tangent P m

/-- An area threshold from a rational upper bound for log 2. -/
def cut (c m : Nat) : Nat := c*m*1000000/693147181

def first (c m p : Nat) : Nat := cut c m + 1 + ((p + cut c m + 1) % 2)

def extract (z off c m p : Nat) : Nat :=
  (z >>> (bits * (off + first c m p))) % ((1 <<< (2*bits)) - 1)

def loopAt (a b n c : Nat) : Nat := extract (loop a b n) (2*offset n) c (2*n) 0

def arcAt (P : Mode) (m c : Nat) : Nat :=
  extract (arc P m) (offset m) c m (if P.rotated && P.odd then m%2 else 0)

def maxArc (m c : Nat) : Nat :=
  max (max (arcAt ⟨false,false⟩ m c) (arcAt ⟨false,true⟩ m c))
    (max (arcAt ⟨true,false⟩ m c) (arcAt ⟨true,true⟩ m c))

def unit : Nat := 10^21
def grid : Nat := 10^100

def expNum (c : Nat) : Nat :=
  if c = 867 then 420210291064050295737 else
  if c = 954 then 385197149167755194176 else
  if c = 1040 then 353454681958780148153 else
  if c = 1127 then 324003811295914138993 else
  if c = 1214 then 297006872712810514993 else 272531793034012603123

/-- One-sided rounding of the factor exp(-2 n θ)/n. -/
def coeff (c n : Nat) : Nat := grid * (expNum c)^(2*n) / (n * unit^(2*n)) + 1

def weighted (a b c : Nat) : Nat :=
  accum (fun i => coeff c (i+1) * (a*b)^(52-(i+1)) * loopAt a b (i+1) c) 52

def early (a b : Nat) : Nat :=
  accum (fun i => (a*b)^(52-(i+1)) * loopAt a b (i+1) 867) 10

/-- Probe points and the numerators of signed interpolation weights. -/
structure Probe where
  a : Nat
  b : Nat
  pos : Nat
  neg : Nat
  small : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat

def Probe.value (s : Probe) (c : Nat) : Nat :=
  if c = 867 then s.v1 else if c = 954 then s.v2 else if c = 1040 then s.v3 else
  if c = 1127 then s.v4 else if c = 1214 then s.v5 else s.v6

def Probe.correct (s : Probe) : Prop :=
  0 < s.a ∧ s.a ≤ 13 ∧ 0 < s.b ∧ s.b ≤ 13 ∧
  early s.a s.b = s.small ∧ weighted s.a s.b 867 = s.v1 ∧ weighted s.a s.b 954 = s.v2 ∧
  weighted s.a s.b 1040 = s.v3 ∧ weighted s.a s.b 1127 = s.v4 ∧
  weighted s.a s.b 1214 = s.v5 ∧ weighted s.a s.b 1300 = s.v6

end Kernel
end Paper.DepthCount
