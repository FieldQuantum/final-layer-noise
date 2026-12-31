import Paper.Seeded.ColumnSample
import Paper.Seeded.ColumnGrowth
import Paper.Seeded.ColumnArithmetic

/-!
# A polynomial for the whole column schedule

The bit budget consists of oracle calls, conversion of the returned signed
streams, and the priced word trace. The product of the raw number of
operations with the bit price is intentionally conservative. The quadratic
price covers even a multiplication of two maximal signed operands. The
readout consumes exactly three arrays of b-bit independent words.

Here A and r are any fixed natural coefficient and exponent for the input
oracle, charged once per real component. Taking A = 0 gives the cost
after input delivery. No bit charge is assigned to a real-valued operation
on a Haar gate.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnBudget

open Real Paper.Seeded.FinitePrecision Paper.Seeded.AdaptiveWindow Paper.Seeded.ColumnGrowth
open Paper.Seeded.ColumnSample Paper.Seeded.ColumnSweep Paper.Seeded.ColumnSchedule Paper.Seeded.ColumnArithmetic

noncomputable def width (K : ℝ) (L : ℕ) (ε : ℝ) := window L (K * log (2 * ↑(L*L) / ε))
noncomputable def bits (L : ℕ) (ε : ℝ) := coinBits (L*L) (ε/2)
def precision (L d b : ℕ) := GatePrecision.precision L d (L*L+b)

/-- Pair keys use 8H bits. Keep a separate allowance for even the
longest address in a layer or in the flat array of input entries. -/
def registers (L d w b : ℕ) :=
  let H := slots d w
  let p := precision L d b + 2
  scale L p H + 1 + b + (8*H + p + 2) + (L*L + d*(L*L) + d + 32)

def randomBits (L b : ℕ) := 3*(L*L)*b

def components (L d : ℕ) := 32*(d*(L*L))

def prepare (L d b : ℕ) :=
  let p := precision L d b
  components L d * (16*(p+2)+5) + (16*(b+1)+5)

def oracle (A r L d b : ℕ) :=
  let p := precision L d b
  (components L d + 1) * (A * (L*L + p + b + 4)^r)

def cost (A r L d w b : ℕ) :=
  oracle A r L d b + prepare L d b + wordBound L d w b * bitUnits (registers L d w b)

variable {f g h : ℕ → ℝ → ℕ} {K : ℝ}

theorem poly_precision (d : ℕ) : Poly (fun L ε => precision L d (bits L ε)) := by
  have n := poly_side.mul poly_side
  exact ((n.add (poly_const 1)).add ((poly_const 6).mul ((poly_const d).mul n))).add
    (n.add poly_bits)

theorem poly_slots (hK : 0 < K) (d : ℕ) :
    Poly (fun L ε => slots d (width K L ε)) :=
  (poly_const d).mul (((poly_window hK).add (poly_const (2*d))).add (poly_const 1))

theorem poly_registers (hK : 0 < K) (d : ℕ) :
    Poly (fun L ε => registers L d (width K L ε) (bits L ε)) := by
  have H := poly_slots hK d
  have p := (poly_precision d).add (poly_const 2)
  have n := poly_side.mul poly_side
  have s := (((poly_const 4).mul H).add
    (((p.add (poly_const 1)).mul (poly_const 2)).mul H)).mul (poly_side.add (poly_const 1))
  exact (((s.add (poly_const 1)).add poly_bits).add
    ((((poly_const 8).mul H).add p).add (poly_const 2))).add
    (((n.add ((poly_const d).mul n)).add (poly_const d)).add (poly_const 32))

theorem poly_factor (hn : Poly f) (hm : Poly g) (hH : Poly h) :
    Poly (fun L ε => factorOps (f L ε) (g L ε) (h L ε)) := by
  have get := hm.add (poly_const 1)
  have addr := ((get.add (hm.mul (((poly_const 2).mul get).add
    (poly_const 4)))).add ((poly_const 4).mul hH)).add (poly_const 12)
  have wire := (poly_const 1).add (hm.mul ((addr.add ((poly_const 3).mul get)).add (poly_const 8)))
  have pad := hH.mul ((hm.mul (addr.add (poly_const 2))).add (((poly_const 4).mul hH).add (poly_const 4)))
  have gate := hm.mul ((((((poly_const 4).mul wire).add ((poly_const 2).mul addr)).add
    ((poly_const 9).mul get)).add (poly_const (2*16))).add (poly_const 12))
  have site := hn.mul ((((poly_const 2).mul wire).add ((poly_const 2).mul hn)).add (poly_const 12))
  exact ((pad.add gate).add site).add (poly_const 4)

theorem poly_setup (hK : 0 < K) (d : ℕ) :
    Poly (fun L ε => setupOps L d (slots d (width K L ε))) := by
  have H := poly_slots hK d
  have n := poly_side.mul poly_side
  have m := (poly_const d).mul n
  have Q := poly_alphabet hK d
  have scan := ((poly_const 2).mul n).add (poly_const 12)
  have c := ((n.mul scan).add ((poly_const d).mul ((((poly_const 16).mul n).mul n).add
    (poly_const 4)))).add (m.mul scan)
  have check := ((poly_side.add (poly_const 4)).mul (m.add (poly_const 1))).mul (m.add (poly_const 8))
  have labels := (Q.mul (H.add (poly_const 2))).add ((poly_side.add (poly_const 1)).mul
    ((((Q.pow 2).mul (poly_const 4)).add Q).add (poly_const 1)))
  exact (c.add ((poly_const 2).mul (check.add labels))).add (poly_const 32)

theorem poly_dp (hq : Poly f) (hm : Poly g) :
    Poly (fun L ε => ColumnDP.work (f L ε) L (g L ε)) := by
  have pair := hq.pow 2
  have t := (hq.mul ((hm.add pair).add (poly_const 4))).add (poly_const 1)
  exact ((pair.mul (poly_const 2)).add (poly_side.mul (pair.mul t))).add
    (hq.mul (pair.add (poly_const 2)))

theorem poly_words (hK : 0 < K) (d : ℕ) :
    Poly (fun L ε => wordBound L d (width K L ε) (bits L ε)) := by
  have n := poly_side.mul poly_side
  have m := (poly_const d).mul n
  have M := poly_factor n m (poly_slots hK d)
  have D := (poly_setup hK d).add ((poly_const 2).mul (poly_dp (poly_alphabet hK d) M))
  have target := (n.add (poly_const 8)).add D
  have random := ((poly_const 3).mul n).mul poly_bits
  have out := n.mul (((n.mul n).add ((poly_const 8).mul n)).add (poly_const 16))
  have fixed := ((((poly_const 40).mul (m.add (poly_const 1))).add random).add out).add (poly_const 16)
  exact fixed.add (n.mul target)

/-- No dependence of the coefficient or degree on ε, L, the random
circuit, the oracle answers, the realized mask or the sample. -/
theorem polynomial (hK : 0 < K) (d A r : ℕ) :
    Poly (fun L ε => cost A r L d (width K L ε) (bits L ε)) := by
  have n := poly_side.mul poly_side
  have p := poly_precision d
  have c := (poly_const 32).mul ((poly_const d).mul n)
  have arg := ((n.add p).add poly_bits).add (poly_const 4)
  have input := (c.add (poly_const 1)).mul ((poly_const A).mul (arg.pow r))
  have prep := (c.mul (((poly_const 16).mul (p.add (poly_const 2))).add (poly_const 5))).add
    (((poly_const 16).mul (poly_bits.add (poly_const 1))).add (poly_const 5))
  have wide := ((poly_const 2).mul (poly_registers hK d)).add (poly_const 4)
  have bit := (poly_const 16).mul ((poly_const 100).mul ((wide.add (poly_const 2)).pow 2))
  exact (input.add prep).add ((poly_words hK d).mul bit)

end Paper.Seeded.ColumnBudget
