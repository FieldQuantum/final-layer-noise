import Paper.ObservableProgramDefs
import Paper.OracleInputAdapter

/-!
# Binary implementation of the S7 estimator

The two inputs are an arbitrary seeded sampler and a dyadic value
program. Each returns its result and a bit-operation count including the
cost of reading its own input. Their results are passed by reference.
The loop makes exactly one call to each for each independent seed.
The sum is accumulated by a signed ripple adder. One shift forms the
denominator, so a reduced-fraction algorithm is unnecessary.

Counters are instrumentation and do not participate in the arithmetic.
-/
set_option autoImplicit false
namespace Paper.ObservableCost
open Paper.TensorCost Paper.ObservableProgram

variable {R X : Type*} {b m A B : ℕ}

/-- Number of magnitude bits, with a separate sign. -/
def digits (b m : ℕ) := b + (m.log2 + 2)

theorem partial_room {j : ℕ} (hj : j ≤ m) (b : ℕ) :
    j * 2^(b+1) < 2^digits b m := by
  rw [digits, show b + (m.log2 + 2) = m.log2 + 1 + (b+1) by omega, pow_add (2:ℕ) (m.log2+1) (b+1)]
  exact Nat.mul_lt_mul_of_pos_right (hj.trans_lt Nat.lt_log2_self) (by positivity : (0:ℕ) < 2^(b+1))

theorem single_room (b m : ℕ) : 2^(b+1) < 2^digits b m := by
  exact Nat.pow_lt_pow_right (by decide) (by unfold digits; omega)

theorem index_room (b m : ℕ) : m < 2^digits b m := by
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide)
    (by unfold digits; omega))

theorem denominator_room (b m : ℕ) : denominator b m < 2^digits b m := by
  rw [denominator, Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))).trans_lt
    (partial_room le_rfl b)

/-- An initial scan of the public sample count supplies the accumulator
width. The scan and two short unsigned additions use a conservative
upper bound on their operand lengths. -/
def prepare (b m : ℕ) : ℕ × ℕ :=
  let W := b + m + 2
  let s := OracleInput.logScan m m
  let t := Bit.add W s.1 2
  let y := Bit.add W b t.1
  (y.1, s.2 + t.2 + y.2)

theorem prepare_spec (b m : ℕ) :
    (prepare b m).1 = digits b m ∧ (prepare b m).2 ≤ 128 * (b+m+3)^2 := by
  let W := b + m + 2
  have h : W < 2^W := Nat.lt_two_pow_self
  have hl := Nat.log2_le_self m
  have hw : W = b + m + 2 := rfl
  obtain ⟨es,cs⟩ := OracleInput.logScan_spec (Nat.lt_two_pow_self (n := m))
  obtain ⟨et,ct⟩ := Bit.add_spec (w := W) (x := m.log2) (y := 2) (by omega) (by omega)
  obtain ⟨ey,cy⟩ := Bit.add_spec (w := W) (x := b) (y := m.log2+2) (by omega) (by omega)
  simp only [prepare, ← hw, es, et, ey, digits, true_and]
  nlinarith only [ct, cy, cs, hw]

/-- Each iteration passes a seed to the sampler, passes the resulting
string to the service and adds the signed answer. Control, index updates
and copies of the accumulator receive an additional linear charge. -/
def collect (W : ℕ) (run : R → X × ℕ) (g : X → ℤ × ℕ) :
    (m : ℕ) → (Fin m → R) → ℤ × ℕ
  | 0, _ => (0,0)
  | j+1, r =>
    let a := collect W run g j (fun i => r i.castSucc)
    let x := run (r (Fin.last j))
    let y := g x.1
    let z := Bit.iadd W a.1 y.1
    (z.1, a.2 + x.2 + y.2 + z.2 + 64*(W+1))

def stepCost (A B W : ℕ) := A + B + 512 * (W+1)^2

variable {run : R → X × ℕ} {g : X → ℤ × ℕ}

private theorem step_le {a x y z c d w : ℕ} (ha : a ≤ c) (hx : x ≤ A)
    (hy : y ≤ B) (hz : z + d ≤ 512*(w+1)^2) :
    a + x + y + z + d ≤ c + stepCost A B w := by
  unfold stepCost
  omega

/-- Simultaneous invariant on all prefixes, including the partial sum
before a call of the adder. -/
theorem collect_spec (hrun : ∀ x, (run x).2 ≤ A) (hg : ∀ x, (g x).2 ≤ B)
    (hmag : ∀ x, (g x).1.natAbs ≤ 2^(b+1)) {j : ℕ} (hj : j ≤ m) (r : Fin j → R) :
    let z := collect (digits b m) run g j r
    z.1 = numerator (fun u => (run u).1) (fun x => (g x).1) r ∧
      z.1.natAbs ≤ j * 2^(b+1) ∧ z.2 ≤ j * stepCost A B (digits b m) := by
  induction j with
  | zero => simp [collect, numerator]
  | succ j ih =>
    let W := digits b m
    let a := collect W run g j (fun i => r i.castSucc)
    let x := run (r (Fin.last j))
    let y := g x.1
    let z := Bit.iadd W a.1 y.1
    obtain ⟨ea,ha,ca⟩ := ih (by omega) (fun i => r i.castSucc)
    have hy : y.1.natAbs ≤ 2^(b+1) := hmag _
    have ha' : a.1.natAbs < 2^W := ha.trans_lt (partial_room (by omega : j ≤ m) b)
    have hy' : y.1.natAbs < 2^W := hy.trans_lt (single_room b m)
    obtain ⟨ez,cz⟩ := Bit.iadd_spec ha' hy'
    change z.1 = _ ∧ z.1.natAbs ≤ _ ∧ a.2 + x.2 + y.2 + z.2 + 64*(W+1) ≤ _
    refine ⟨?_, ?_, ?_⟩
    · change a.1 = _ at ea
      rw [ez, ea, numerator, numerator, Fin.sum_univ_castSucc]
    · rw [ez, Nat.succ_mul]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ha hy)
    · rw [Nat.succ_mul j]
      have cx : x.2 ≤ A := hrun _
      have cy : y.2 ≤ B := hg _
      have hs : z.2 + 64*(W+1) ≤ 512*(W+1)^2 := by
        change z.2 ≤ 256*(W+1)^2 at cz
        nlinarith
      change a.2 ≤ j * stepCost A B W at ca
      exact step_le ca cx cy hs

/-- Output the numerator and positive denominator in binary when m > 0. -/
def estimate (run : R → X × ℕ) (b : ℕ) (g : X → ℤ × ℕ) (r : Fin m → R) :
    (ℤ × ℕ) × ℕ :=
  let p := prepare b m
  let z := collect p.1 run g m r
  let den := Bit.shl p.1 m b
  ((z.1, den.1), p.2 + z.2 + den.2 + 64*(p.1+1))

def budget (A B b m : ℕ) :=
  m * stepCost A B (digits b m) + 512 * (b+m+3)^2

theorem estimate_spec (hrun : ∀ x, (run x).2 ≤ A) (hg : ∀ x, (g x).2 ≤ B)
    (hmag : ∀ x, (g x).1.natAbs ≤ 2^(b+1)) (r : Fin m → R) :
    (estimate run b g r).1 =
      (numerator (fun u => (run u).1) (fun x => (g x).1) r, denominator b m) ∧
    (estimate run b g r).2 ≤ budget A B b m := by
  obtain ⟨ep,cp⟩ := prepare_spec b m
  obtain ⟨ez,_,cz⟩ := collect_spec hrun hg hmag (le_refl m) r
  obtain ⟨ed,cd⟩ := Bit.shl_spec (index_room b m) b
  simp only [estimate, ep, ez, ed, denominator, Nat.mul_comm m (2^b), true_and]
  have hd : digits b m ≤ b + m + 2 := by
    unfold digits
    have := Nat.log2_le_self m
    omega
  unfold budget
  nlinarith only [cp, cd, cz, hd]

theorem estimate_size (hrun : ∀ x, (run x).2 ≤ A) (hg : ∀ x, (g x).2 ≤ B)
    (hmag : ∀ x, (g x).1.natAbs ≤ 2^(b+1)) (r : Fin m → R) :
    let y := (estimate run b g r).1
    y.1.natAbs < 2^digits b m ∧ y.2 < 2^digits b m := by
  have hz := (collect_spec hrun hg hmag (le_refl m) r).2.1
  simp only [estimate, (prepare_spec b m).1, (Bit.shl_spec (index_room b m) b).1]
  rw [Nat.mul_comm m (2^b)]
  exact ⟨hz.trans_lt (partial_room le_rfl b), denominator_room b m⟩

theorem estimate_rat (hrun : ∀ x, (run x).2 ≤ A) (hg : ∀ x, (g x).2 ≤ B)
    (hmag : ∀ x, (g x).1.natAbs ≤ 2^(b+1)) (r : Fin m → R) :
    let y := (estimate run b g r).1
    (y.1 : ℚ) / y.2 =
      ObservableProgram.estimate (fun u => (run u).1) b (fun x => (g x).1) r := by
  rw [(estimate_spec hrun hg hmag r).1]
  rfl

end Paper.ObservableCost
