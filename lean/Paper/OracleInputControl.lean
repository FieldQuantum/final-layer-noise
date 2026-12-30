import Paper.OracleInputAdapter
import Paper.CycleColumnsPolynomial
import Paper.OracleInputTV

/-!
# Numerical input lengths, oracle charges and random words

The count here includes requesting all gate and mask-rate answers,
adapting their binary fields, preparing the integer parameters, reading
the random bits and the bounded-word simulation. The oracle itself can
use any implementation within its stated service-time bound.
-/
set_option autoImplicit false
namespace Paper.OracleInput
open Paper.Circuit Paper.ReadoutSeeds Paper.TensorCost Paper.CycleColumns

/-- Length allowance for all words used by the scalar preprocessing.
The allowance is given in digits. It is deliberately loose. -/
def setupWidth (d K A n M : ℕ) :=
  n + d + K + M + A + n*M + K*scale n M + precisionAt d n M + 16

def setupBudget (d K A n M : ℕ) := 64*opCost (setupWidth d K A n M)

/-- Uniform base-two exponent for the uniform seed space. -/
def randomBits (n M : ℕ) := 2 * n * bits n M

theorem seed_size (L M : ℕ) :
    Fintype.card (Seed L (bits (L*L) M)) = 2 ^ randomBits (L*L) M := seed_card _ _

theorem randomBits_polynomial : PolynomialIn randomBits :=
  open PolynomialIn in ((const 2).mul sites).mul bitLength

/-- The largest requested component accuracy is r+2 for a gate. -/
def request (d n M : ℕ) := precisionAt d n M + 2

theorem noise_request (d n M : ℕ) : bits n M + 1 ≤ request d n M := by
  unfold request precisionAt
  omega

theorem request_polynomial (d : ℕ) : PolynomialIn (request d) :=
  (precision_polynomial d).add (PolynomialIn.const 2)

/-- A polynomial service bound in the number of sites and requested
precision gives one a priori allowance for all answers, including
their binary encoding lengths. The answer must be written in that time. -/
def allowance (d T j n M : ℕ) := T*(n + request d n M + 1)^j

theorem allowance_polynomial (d T j : ℕ) : PolynomialIn (allowance d T j) :=
  open PolynomialIn in (const T).mul (((sites.add (request_polynomial d)).add (const 1)).pow j)

theorem allowance_le {d T j n M p : ℕ} (hp : p ≤ request d n M) :
    T*(n + p + 1)^j ≤ allowance d T j n M := by
  unfold allowance
  gcongr

/-- Bit cost including a single request for the common noise parameter.
The seed is always independent of the oracle replies. -/
def totalBudget (d K A n M : ℕ) :=
  setupBudget d K A n M + randomBits n M + replyBudget A (precisionAt d n M) d n +
  (A + adaptCost A (bits n M)) + costAt d K n M

open PolynomialIn
variable {α f : ℕ → ℕ → ℕ}

theorem setup_polynomial (d K : ℕ) (hα : PolynomialIn α) :
    PolynomialIn (fun n M => setupBudget d K (α n M) n M) := by
  have hs : PolynomialIn scale :=
    ((sites.mul accuracy).add (const 1)).mono scale_le
  have hw : PolynomialIn (fun n M => setupWidth d K (α n M) n M) :=
    ((((((((sites.add (const d)).add (const K)).add accuracy).add hα).add
      (sites.mul accuracy)).add ((const K).mul hs)).add (precision_polynomial d)).add (const 16))
  exact (const 64).mul ((const 16384).mul ((hw.add (const 1)).pow 2))

theorem adapt_polynomial (hα : PolynomialIn α) (hf : PolynomialIn f) :
    PolynomialIn (fun n M => adaptCost (α n M) (f n M)) :=
  (const 16384).mul ((((hf.add hα).add (const 6)).add (const 1)).pow 2)

theorem reply_polynomial (d : ℕ) (hα : PolynomialIn α) :
    PolynomialIn (fun n M => replyBudget (α n M) (precisionAt d n M) d n) := by
  have hs := hα.add (adapt_polynomial hα ((precision_polynomial d).add (const 1)))
  exact (((const 16).mul (const d)).mul sites).mul (hs.add hs)

theorem total_polynomial (d K : ℕ) (hα : PolynomialIn α) :
    PolynomialIn (fun n M => totalBudget d K (α n M) n M) :=
  ((((setup_polynomial d K hα).add randomBits_polynomial).add
    (reply_polynomial d hα)).add (hα.add (adapt_polynomial hα bitLength))).add
      (cost_polynomial d K)

theorem service_polynomial (d K T j : ℕ) :
    PolynomialIn (fun n M => totalBudget d K (allowance d T j n M) n M) :=
  total_polynomial d K (allowance_polynomial d T j)

variable {L d K M A b : ℕ}

/-- The arithmetic generating the headers can be carried out in these
words, even before clipping the proposed history to the lattice. -/
structure HeadersFit (L d K M A w : ℕ) : Prop where
  side : L < w
  sites : L*L < w
  inverse : M < w
  coefficient : K < w
  depth : d < w
  allowance : A < w
  product : L*L*M < w
  bitLength : scale (L*L) M < w
  randomDigit : bits (L*L) M < w
  proposed : K*scale (L*L) M < w
  actual : rows L K M < w
  gates : d*(L*L) < w
  requests : request d (L*L) M < w
  adapter : adaptWidth (gateBits L d M+1) A < w
  power : 2^bits (L*L) M < 2^w

theorem headers_fit (L d K M A : ℕ) :
    HeadersFit L d K M A (setupWidth d K A (L*L) M) := by
  have hl : L ≤ L*L := by nlinarith
  have hs := scale_le (L*L) M
  have hw := rows_le L K M
  have hg : gateBits L d M = precisionAt d (L*L) M := rfl
  constructor <;> try apply Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
  all_goals
    simp only [setupWidth,request,adaptWidth,hg,precisionAt,bits]
    omega

/-- The supplied width bounds provide
a direct schedule-independent time allowance for computing the bit length. -/
theorem scale_scan (L d K M A : ℕ) :
    let w := setupWidth d K A (L*L) M
    (logScan w (L*L*M)).1 + 1 = scale (L*L) M ∧
      (logScan w (L*L*M)).2 ≤ opCost w := by
  intro w
  have hx := (headers_fit L d K M A).product.trans Nat.lt_two_pow_self
  obtain ⟨he,hc⟩ := logScan_spec hx
  exact ⟨congrArg (·+1) he, hc.trans (Nat.mul_le_mul_right _ (by decide))⟩

/-- Before clipping, an adapted scalar has at most p+2 magnitude bits
whenever its exact value is a probability. -/
theorem Valid.threshold_size {x : Dyad} {y : ℝ} (h : Valid (b+1) y x)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (quantize b x).natAbs ≤ 2^(b+1) := by
  have hq := h.quantized
  have hp : (0 : ℝ) < 2^b := by positivity
  have hab : |(quantize b x : ℝ) / 2^b| ≤ 2 := by
    rw [abs_le]
    have hh := abs_le.mp hq
    have h1 : (1:ℝ) / 2^b ≤ 1 := (div_le_one hp).mpr
      (one_le_pow₀ (by norm_num))
    constructor <;> linarith
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,← pow_succ',← Int.cast_abs,← Int.cast_natAbs] at hab
  exact_mod_cast hab

end Paper.OracleInput
