import Paper.RouteQuantifiers
import Paper.TensorCostReader

/-!
# Producing inverse-accuracy words from the register size

For a fixed positive integer r the targets n^(-r) and n^(-1/r)
need no size-dependent table of words. Use the existing binary
multiplier, adder and comparator. A scan of n candidates suffices
for the root. The scan counter and current best candidate are both
binary words. The extra padded operations pay for copies and control.
-/

set_option autoImplicit false
namespace Paper.RouteQuantifiers
open Paper.TensorCost

variable {n k r x m : ℕ}

private def wordWidth (r n : ℕ) : ℕ := n*(r+1)

private theorem fits (n r : ℕ) : n < 2^wordWidth r n :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right n (Nat.succ_pos _)))

private theorem power_fits (hn : 1 ≤ n) (hx : x ≤ n) (hm : m ≤ r) :
    x^m < 2^wordWidth r n := by
  have h := Nat.pow_le_pow_left (hx.trans (Nat.lt_two_pow_self (n := n)).le) m
  rw [← pow_mul] at h
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide)
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le hm) hn))

private theorem linear_charge (w : ℕ) : 32*(w+1) ≤ opCost w := by
  unfold opCost
  nlinarith

private def scan (w n r : ℕ) : ℕ → (ℕ × ℕ) × ℕ
  | 0 => ((0,0),0)
  | t+1 =>
    let s := scan w n r t
    let i := Bit.add w s.1.1 1
    let p := bitPower w i.1 r
    let u := Bit.lt w p.1 n
    ((i.1,if u.1 then i.1 else s.1.2),s.2+i.2+p.2+u.2+2*opCost w)

private theorem scan_spec (hn : 1 ≤ n) (r : ℕ) (hk : k ≤ n) :
    let w := wordWidth r n
    (scan w n r k).1 = (k,Nat.findGreatest (fun i => i^r < n) k) ∧
    (scan w n r k).2 ≤ k*((r+4)*opCost w) := by
  intro w
  have hw : n < 2^w := fits n r
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    obtain ⟨hv,ht⟩ := ih (by omega)
    obtain ⟨hi,hc⟩ := Bit.add_spec ((Nat.le_of_succ_le hk).trans_lt hw) (hn.trans_lt hw)
    obtain ⟨hp,hp'⟩ := bitPower_spec (hk.trans_lt hw)
      (n := r) (fun _ h => power_fits hn hk h)
    have hk' : (k+1)^r < 2^w := power_fits hn hk (le_refl r)
    obtain ⟨hu,hu'⟩ := Bit.lt_spec hk' hw
    simp only [scan,hv,hi,hp,hu,decide_eq_true_eq,Nat.findGreatest_succ]
    refine ⟨trivial,?_⟩
    calc
      _ ≤ k*((r+4)*opCost w) + opCost w + r*opCost w + opCost w + 2*opCost w :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht
          (hc.trans (linear_charge w))) hp') (hu'.trans (linear_charge w))) _
      _ = _ := by ring

/-- The integer-exponent program takes n as input. -/
def powerWord (r n : ℕ) : ℕ × ℕ :=
  let w := wordWidth r n
  let p := bitPower w n r
  (p.1,p.2+4*opCost w)

/-- The reciprocal-exponent program uses the same width throughout. -/
def rootWord (r n : ℕ) : ℕ × ℕ :=
  let w := wordWidth r n
  let s := scan w n r n
  let p := Bit.add w s.1.2 1
  (p.1,s.2+p.2+4*opCost w)

def setupFactor (r : ℕ) : ℕ := (r+9)*16384*(r+2)^2

private theorem polynomial_charge (hn : 1 ≤ n) (r : ℕ) :
    (n*(r+4)+5)*opCost (wordWidth r n) ≤ setupFactor r * n^3 := by
  have ha : n*(r+4)+5 ≤ n*(r+9) := by nlinarith
  have hw : wordWidth r n + 1 ≤ n*(r+2) := by unfold wordWidth; nlinarith
  exact (Nat.mul_le_mul ha (Nat.mul_le_mul_left 16384 (Nat.pow_le_pow_left hw 2))).trans_eq
    (by unfold setupFactor; ring)

theorem power_word (hn : 1 ≤ n) (r : ℕ) :
    (powerWord r n).1 = ⌈1 / (n:ℝ) ^ (-(r:ℝ))⌉₊ ∧
      (powerWord r n).2 ≤ setupFactor r * n^3 := by
  let w := wordWidth r n
  obtain ⟨he,hc⟩ := bitPower_spec (fits n r) (n := r)
    (fun _ h => power_fits hn le_rfl h)
  refine ⟨he.trans (integer_parameter n r).symm,?_⟩
  have hh : r+4 ≤ n*(r+4)+5 := (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_add_right _ _)
  exact (Nat.add_le_add_right hc (4*opCost w)).trans
    (by rw [← add_mul]; exact (Nat.mul_le_mul_right _ hh).trans (polynomial_charge hn r))

theorem root_word (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (rootWord r n).1 = ⌈1 / (n:ℝ) ^ (-(r:ℝ)⁻¹)⌉₊ ∧
      (rootWord r n).2 ≤ setupFactor r * n^3 := by
  let w := wordWidth r n
  obtain ⟨he,hc⟩ := scan_spec hn r (le_refl n)
  have hb : (scan w n r n).1.2 ≤ n := by
    rw [he]
    exact Nat.findGreatest_le _
  obtain ⟨hi,ht⟩ := Bit.add_spec (hb.trans_lt (fits n r)) (hn.trans_lt (fits n r))
  refine ⟨hi.trans ?_,?_⟩
  · rw [he,(root_parameter hn hr).1]
    rfl
  · refine (Nat.add_le_add_right (Nat.add_le_add hc (ht.trans (linear_charge w)))
      (4*opCost w)).trans ?_
    exact le_trans (le_of_eq (by unfold w; ring)) (polynomial_charge hn r)

end Paper.RouteQuantifiers
