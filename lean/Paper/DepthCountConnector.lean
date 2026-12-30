import Paper.DepthCountNumerics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Perpendicular connectors in the matching update (SM S11)

A connector consists of two parallel bonds, with up to two perpendicular
edges monitored. Absent gates leave their labels fixed. The two fair bits
are always sampled, including unused bits. The finite certificate pairs
the four outcomes so that in each pair one signed gain is nonpositive.
-/
set_option autoImplicit false

namespace Paper.DepthCount

abbrev Bits := Bool × Bool

structure Connector where
  gates : Bits
  observed : Bits
  left : Bits
  right : Bits

namespace Connector

def valid (g : Connector) : Prop :=
  (g.observed.1 && g.observed.2) = true → (g.gates.1 && g.gates.2) = true

def mixed (gate : Bool) (s : Bits) : Bool := gate && (s.1 != s.2)

def update (gate : Bool) (s : Bits) (coin : Bool) : Bits :=
  if mixed gate s then (coin, coin) else s

def charge (g : Connector) : ℕ :=
  (mixed g.gates.1 g.left).toNat + (mixed g.gates.2 g.right).toNat

def count (sel a b : Bits) : ℤ :=
  ((sel.1 && (a.1 != b.1)).toNat : ℤ) + ((sel.2 && (a.2 != b.2)).toNat : ℤ)

def gain (g : Connector) (positive : Bool) (t : Bits) : ℤ :=
  let d := count g.observed (update g.gates.1 g.left t.1) (update g.gates.2 g.right t.2) -
    count g.observed g.left g.right
  if positive then d else -d

private abbrev paired (m a b : ℤ) : Prop :=
  a ≤ m ∧ b ≤ m ∧ (a ≤ 0 ∨ b ≤ 0)

private abbrev good (g : Connector) (p : Bool) : Prop :=
  let a := g.gain p (false, false)
  let b := g.gain p (false, true)
  let c := g.gain p (true, false)
  let d := g.gain p (true, true)
  (paired g.charge a d ∧ paired g.charge b c) ∨
  (paired g.charge a b ∧ paired g.charge c d)

/-- All legal local gate configurations and both signs, including the
192 nonzero-charge tests of the accompanying finite audit. -/
private theorem finite_check (g : Connector) (hv : g.valid) (p : Bool) : good g p := by
  rcases g with ⟨⟨ga,gb⟩,⟨sa,sb⟩,⟨a,b⟩,⟨c,d⟩⟩
  revert hv
  revert p a b c d
  unfold valid
  cases ga <;> cases gb <;> cases sa <;> cases sb <;> decide +kernel

theorem charge_cases (g : Connector) :
    g.charge = 0 ∨ g.charge = 1 ∨ g.charge = 2 := by
  unfold charge
  cases mixed g.gates.1 g.left <;> cases mixed g.gates.2 g.right <;> decide

private theorem pair_bound {z : ℝ} (hz : 0 ≤ z) {m a b : ℤ} (h : paired m a b) :
    Real.exp (z * ((a : ℝ) - m)) + Real.exp (z * ((b : ℝ) - m)) ≤
      1 + Real.exp (-(z * m)) := by
  have unit : ∀ u : ℤ, u ≤ m → Real.exp (z * ((u : ℝ) - m)) ≤ 1 := by
    intro u hu
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr (by exact_mod_cast hu)))
  have low : ∀ u : ℤ, u ≤ 0 → Real.exp (z * ((u : ℝ) - m)) ≤ Real.exp (-(z * m)) := by
    intro u hu
    rw [Real.exp_le_exp, mul_sub]
    have hzu := mul_nonpos_of_nonneg_of_nonpos hz (show (u : ℝ) ≤ 0 by exact_mod_cast hu)
    linarith only [hzu]
  rcases h with ⟨ha, hb, ha' | hb'⟩
  · rw [add_comm]
    exact add_le_add (unit _ hb) (low _ ha')
  · exact add_le_add (unit _ ha) (low _ hb')

noncomputable def moment (g : Connector) (p : Bool) (z : ℝ) : ℝ :=
  ∑ t : Bits, Real.exp (z * ((g.gain p t : ℝ) - g.charge)) / 4

theorem moment_nonneg (g : Connector) (p : Bool) (z : ℝ) : 0 ≤ g.moment p z := by
  unfold moment
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem moment_le (g : Connector) (hv : g.valid) (p : Bool) {z : ℝ} (hz : 0 ≤ z) :
    g.moment p z ≤ fairMoment (-(z * g.charge)) := by
  unfold moment fairMoment
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rcases finite_check g hv p with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    have ha := pair_bound hz h1 <;> have hb := pair_bound hz h2 <;>
    push_cast at ha hb <;> linarith only [ha,hb]

/-- A two-coin perpendicular connector satisfies the exponential-moment
comparison, squared to avoid a fractional power. -/
theorem moment_sq (g : Connector) (hv : g.valid) (p : Bool) {z : ℝ} (hz : 0 ≤ z) :
    (g.moment p z)^2 ≤ (fairMoment (-(2 * z))) ^ g.charge := by
  refine le_trans (pow_le_pow_left₀ (g.moment_nonneg p z) (g.moment_le hv p hz) 2) ?_
  rcases g.charge_cases with h|h|h <;> rw [h]
  · norm_num [fairMoment]
  · norm_num only [Nat.cast_one, mul_one, pow_one]
    rw [show -(2 * z) = -z + -z by ring, show fairMoment (-z + -z) =
      (1 + Real.exp (-z) * Real.exp (-z)) / 2 by rw [fairMoment, Real.exp_add]]
    unfold fairMoment
    nlinarith only [sq_nonneg (1 - Real.exp (-z))]
  · simp only [Nat.cast_ofNat, mul_comm z 2, le_refl]

end Connector
end Paper.DepthCount
