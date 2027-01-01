import Paper.TensorChainWork

/-!
# Budgets for constructing and contracting one integer query

We count coefficient operations, digit operations and scans in a word model.
A word can hold one signed coordinate or one address. The word length is
bounded separately. Loop and scan charges include passes over all candidates,
even where an equality test can return early.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Real Paper.Circuit Paper.AdaptiveWindow

variable {L d : ℕ}

theorem height_le_L (w d : ℕ) (i : Site L) : height w d i ≤ L := by
  unfold height
  omega

theorem dim_bits (w d : ℕ) (i : Site L) :
    dim w d i ≤ 2 ^ (2*(d+1)*L) := by
  rw [dim, pow_mul, pow_mul]
  exact Nat.pow_le_pow_right (by positivity) (height_le_L _ _ _)

/-- The adaptive full-history branch is included in the polynomial. -/
theorem dim_polynomial {K x : ℝ} (hK : 0 ≤ K) (hx : 1 ≤ x) (d : ℕ) (i : Site L) :
    (dim (window L (K*log x)) d i : ℝ) ≤
      exp (log 4 * (d+1) * (5+2*d)) * x ^ ⌈log 4 * (d+1) * (4*K)⌉₊ := by
  let w := window L (K * log x)
  have hw : (w : ℝ) + 2 * d + 1 ≤ 4 * K * log x + (5 + 2 * d) := by
    have hb : (w : ℝ) ≤ 4 * (K * log x + 1) := window_le L (mul_nonneg hK (log_nonneg hx))
    linarith
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hd : (dim w d i : ℝ) ≤ (4 : ℝ) ^ ((d+1)*(w+2*d+1)) := by
    exact_mod_cast dim_bound w d i
  apply hd.trans
  have he := exp_nat_mul (log 4) ((d+1)*(w+2*d+1))
  rw [exp_log (by norm_num : (0 : ℝ) < 4)] at he
  rw [← he]
  apply le_trans _ ((polynomial_cost (a := log 4 * (d+1)) (by positivity)
    (by linarith) hw).trans _)
  · push_cast
    exact le_of_eq (congrArg exp (by ring))
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil _)

/-- Two mixed-radix digit extractions and the split into copy bits. The
power calculations may use repeated multiplication in the exponent. -/
def digitCost (L d : ℕ) : ℕ := 2*d + L + 24

/-- Checks at one site, including both endpoints of every idle equality,
a full incident-gate scan, access to a layer by list index, and a scan of
the context and record. The last d+2 counts the coefficient products. -/
def wireCost (L d m : ℕ) : ℕ :=
  (2*d+2)*digitCost L d + 8*m + d*(d+8) + 8*(L*L) + 32 + (d+2)

/-- Four input and four output digits, two constant-size gate lookups,
conjugation, addressing and multiplication. -/
def gateCost (L d : ℕ) : ℕ := 8*digitCost L d + 64

/-- One filter pass over all layers plus the local loop overhead. -/
def scanCost (L d m : ℕ) : ℕ := d*(d+16) + 8*m + 8*L + 64

/-- Length and dimension calculations, vector initialization and finishing.
The two terms linear in D also cover the terminal scan. -/
def setupCost (D L d m : ℕ) : ℕ := 32*(L+d+1)^2 + 8*m + 16*D

def wordCharge (D L d m : ℕ) : ℕ :=
  charge D L d m (wireCost L d m) (gateCost L d) (scanCost L d m) + setupCost D L d m

/-- A coarser polynomial convenient for aggregating adaptive queries. -/
def queryBudget (D L d : ℕ) : ℕ := 4096 * (L+d+1)^8 * (D+1)^2

theorem wordCharge_mono {D D' L L' d d' m m' : ℕ}
    (hD : D ≤ D') (hL : L ≤ L') (hd : d ≤ d') (hm : m ≤ m') :
    wordCharge D L d m ≤ wordCharge D' L' d' m' := by
  unfold wordCharge charge wireCost gateCost digitCost scanCost setupCost
  gcongr

private theorem wordCharge_univariate (D n : ℕ) :
    wordCharge D (n+1) (n+1) ((n+1)*((n+1)*(n+1))) ≤ 4096 * (n+1)^8 * (D+1)^2 := by
  unfold wordCharge charge wireCost gateCost digitCost scanCost setupCost
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem wordCharge_le {m : ℕ} (hm : m ≤ d * (L*L)) (D : ℕ) :
    wordCharge D L d m ≤ queryBudget D L d := by
  refine (wordCharge_mono le_rfl ?_ ?_ ?_).trans (wordCharge_univariate D (L+d))
  · omega
  · omega
  · exact hm.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))

theorem queryBudget_mono {D D' : ℕ} (hD : D ≤ D') (L d : ℕ) :
    queryBudget D L d ≤ queryBudget D' L d := by
  unfold queryBudget
  gcongr

theorem queryBudget_polynomial {K x : ℝ} (hK : 0 ≤ K) (hx : 1 ≤ x) (d : ℕ) (i : Site L) :
    let B := exp (log 4 * (d+1) * (5+2*d)) * x ^ ⌈log 4 * (d+1) * (4*K)⌉₊
    (queryBudget (dim (window L (K*log x)) d i) L d : ℝ) ≤
      4096 * ((L : ℝ)+d+1)^8 * (B+1)^2 := by
  intro B
  unfold queryBudget
  push_cast
  gcongr
  exact dim_polynomial hK hx d i

end Paper.TensorChain
