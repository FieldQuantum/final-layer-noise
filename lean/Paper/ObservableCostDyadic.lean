import Paper.ObservableCost
import Paper.ObservableCostSchedule
import Paper.ObservableProgram

/-!
# Adapting the observable value oracle

The oracle gets an integer precision request and may use an arbitrary
dyadic denominator. One guard bit and the bounded shift of the dyadic
adapter turn these values into signed words with a common denominator.
The reported service cost includes the production of the reply. Its
encoded length is bounded independently of the reply's numerical exponent.
-/
set_option autoImplicit false
namespace Paper.ObservableCost

variable {X R : Type*} {n M A B b m : ℕ}
  {f : X → ℝ} {g : ℕ → X → OracleInput.Dyad × ℕ} {ε : ℝ}

structure ResponseFits (f : X → ℝ) (g : ℕ → X → OracleInput.Dyad × ℕ) (B b : ℕ) : Prop where
  valid : ∀ x, OracleInput.Valid (b+1) (f x) (g (b+1) x).1
  encoded : ∀ x, OracleInput.Encoded B (g (b+1) x).1
  service : ∀ x, (g (b+1) x).2 ≤ B

def response (B b : ℕ) (g : ℕ → X → OracleInput.Dyad × ℕ) (x : X) : ℤ × ℕ :=
  let y := g (b+1) x
  let z := OracleInput.adapt B b y.1
  (z.1, y.2 + z.2)

def responseBudget (B b : ℕ) := B + OracleInput.adaptCost B b

theorem ResponseFits.cost (h : ResponseFits f g B b) (x : X) :
    (response B b g x).2 ≤ responseBudget B b :=
  Nat.add_le_add (h.service x) (OracleInput.adapt_spec (h.encoded x) b).2

theorem ResponseFits.error (h : ResponseFits f g B b) (x : X) :
    |ObservableProgram.value b (fun i => (response B b g i).1) x - f x| ≤ 1/(2:ℝ)^b := by
  simp only [ObservableProgram.value, response, (OracleInput.adapt_spec (h.encoded x) b).1]
  rw [abs_sub_comm]
  exact (h.valid x).quantized

theorem ResponseFits.accurate (h : ResponseFits f g B (precision n M)) (hn : 1 ≤ n)
    (he : 0 < ε) (hM : 1/ε ≤ (M : ℝ)) (x : X) :
    |ObservableProgram.value (precision n M)
      (fun i => (response B (precision n M) g i).1) x - f x| ≤ ε/2 :=
  (h.error x).trans (precision_le hn he hM)

theorem ResponseFits.magnitude (h : ResponseFits f g B b) (hf : ∀ x, |f x| ≤ 1) (x : X) :
    (response B b g x).1.natAbs ≤ 2^(b+1) := by
  have hx : |ObservableProgram.value b (fun i => (response B b g i).1) x| ≤ 2 := by
    have he := abs_sub_le (ObservableProgram.value b (fun i => (response B b g i).1) x)
      (f x) 0
    rw [sub_zero,sub_zero] at he
    have hu : 1/(2:ℝ)^b ≤ 1 :=
      div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    exact he.trans ((add_le_add ((h.error x).trans hu) (hf x)).trans (by norm_num))
  unfold ObservableProgram.value at hx
  rw [abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^b), div_le_iff₀ (by positivity)] at hx
  have hz : |(response B b g x).1| ≤ ((2 ^ (b+1) : ℕ) : ℤ) := by
    rw [pow_succ']
    exact_mod_cast hx
  rw [← Int.natCast_natAbs] at hz
  exact_mod_cast hz

theorem ResponseFits.estimate (h : ResponseFits f g B b) (hf : ∀ x, |f x| ≤ 1)
    {run : R → X × ℕ} (hrun : ∀ r, (run r).2 ≤ A) (r : Fin m → R) :
    let y := ObservableCost.estimate run b (response B b g) r
    (y.1.1 : ℚ) / y.1.2 = ObservableProgram.estimate (fun u => (run u).1) b
        (fun x => (response B b g x).1) r ∧
      y.1.1.natAbs < 2^digits b m ∧ y.1.2 < 2^digits b m ∧
      y.2 ≤ budget A (responseBudget B b) b m := by
  have hs := estimate_size hrun h.cost (h.magnitude hf) r
  exact ⟨estimate_rat hrun h.cost (h.magnitude hf) r, hs.1, hs.2,
    (estimate_spec hrun h.cost (h.magnitude hf) r).2⟩

end Paper.ObservableCost
