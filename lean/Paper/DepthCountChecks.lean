import Paper.DepthCountOrder
import Mathlib.Data.Nat.Choose.Basic

/-!
# Finite local cross-checks in the depth audit

The moment proof in DepthCountConnector uses a pairing argument for all
positive parameters. Here we also check the coefficients in the original
finite audit after the substitution v=t/(1+t). Each of the two coins is
always included, so the common denominator for the coefficients is 16.
-/
set_option autoImplicit false

namespace Paper.DepthCount

abbrev Trial := Bits × Bits × Bits × Bits × Bool

def gateTest (t : Trial) : Connector := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1⟩

noncomputable def trials : Finset Trial :=
  Finset.univ.filter fun t =>
    (((gateTest t).observed.1 && (gateTest t).observed.2) = true →
      ((gateTest t).gates.1 && (gateTest t).gates.2) = true) ∧ 0 < (gateTest t).charge

theorem mem_trials (t : Trial) :
    t ∈ trials ↔ (gateTest t).valid ∧ 0 < (gateTest t).charge := by
  simp [trials,Connector.valid]

theorem trials_card : trials.card = 192 := by decide +kernel

abbrev Order := Bits × Bits × Bits × Bits

def orders : Finset Order :=
  Finset.univ.filter fun t => Step.allDistinct t.1 t.2.1 t.2.2.1 t.2.2.2

theorem orders_card : orders.card = 24 := by decide +kernel

namespace Connector

def exponent (g : Connector) (p : Bool) (t : Bits) : ℕ :=
  ((g.charge : ℤ) - g.gain p t).toNat

/-- Coefficient of t^j in t^k (1+t)^(4-k). -/
def coefficient (j k : ℕ) : ℕ :=
  if k ≤ j then Nat.choose (4-k) (j-k) else 0

def four (f : Bits → ℕ) : ℕ :=
  f (false,false) + f (false,true) + f (true,false) + f (true,true)

def comparison (g : Connector) (p : Bool) (j : ℕ) : ℕ :=
  if g.charge = 1 then
    four (fun u => four fun v => coefficient j (g.exponent p u + g.exponent p v))
  else 4 * four (fun u => coefficient j (g.exponent p u))

abbrev polynomialCheck (g : Connector) (p : Bool) : Prop :=
  (∀ u : Bits, 0 ≤ (g.charge : ℤ) - g.gain p u ∧
    g.exponent p u ≤ (if g.charge = 1 then 2 else 4)) ∧
  (∀ j : Fin 5, g.comparison p j ≤ 8 * (coefficient j 0 + coefficient j 2))

theorem polynomial_check (g : Connector) (hv : g.valid) (hp : 0 < g.charge) (p : Bool) :
    g.polynomialCheck p := by
  rcases g with ⟨⟨ga,gb⟩,⟨sa,sb⟩,⟨a,b⟩,⟨c,d⟩⟩
  revert p hv hp
  revert a b c d
  unfold valid
  cases ga <;> cases gb <;> cases sa <;> cases sb <;> decide +kernel

end Connector

end Paper.DepthCount

namespace Paper.DepthCount.Step

def coeffs : Step → ℤ × ℤ × ℤ
  | alternating => (-1,0,1)
  | first => (-1,1,1)
  | second => (0,0,2)

theorem coeffs_phi (t : Step) (u v w : ℝ) :
    t.phi u v w =
      t.coeffs.1*u + t.coeffs.2.1*v + t.coeffs.2.2*w := by
  cases t <;> simp [phi,coeffs]

def cross (p q : Bits) (a : ℤ) : ℤ := if p.1 ≠ q.1 then |a| else 0

/-- All integer checks for one position in a cyclic order. Taking
arbitrary p,q,r,s includes each position in both traversal directions. -/
theorem order_check (p q r s : Bits) (hd : allDistinct p q r s) :
    let x := (classify p q r).coeffs
    let y := (classify q r s).coeffs
    1 + y.1 = x.2.1 ∧ 1 + y.2.1 = x.2.2 ∧
    (1 - x.1) + |y.1| + |y.2.1| + |y.2.2| = 4 ∧
    cross q r y.1 + cross q s y.2.1 + cross q p y.2.2 = 2 ∧
    y.2.2 + max (x.2.2 - 1) 0 ≤ 2 ∧ -1 ≤ x.1 ∧ x.2.1 + x.2.2 ≤ 2 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases r with ⟨e,f⟩
  rcases s with ⟨g,h⟩
  revert hd e f g h
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

end Paper.DepthCount.Step
