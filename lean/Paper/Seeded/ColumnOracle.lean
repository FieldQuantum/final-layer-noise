import Paper.Seeded.ColumnPrecisionBase
import Paper.Seeded.BinaryCost

/-!
# Converting additive dyadic input to the sampler's word layout

For f target fractional bits, the oracle may return any signed integer y
whose value at f+1 fractional bits is accurate to one unit in the last
place. Dropping its last bit by Euclidean division also works for negative
integers. No comparison with the exact real value is involved.

The gate code uses p+1 fractional bits, hence requests p+2. The noise
threshold uses b fractional bits, hence requests b+1. The measurable
floor example only witnesses that the input specification is inhabited.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnOracle
open FinalLayer Paper.HaarMeasure Paper.Seeded.GatePrecision Paper.Seeded.ColumnPrecision
open Paper.Seeded.ColumnInput Paper.Seeded.FinitePrecision

variable {p f b L d : ℕ} {y : ℤ} {x γ : ℝ} {E : Encoder}

def round (y : ℤ) : ℤ := y / 2

theorem round_error (he : |(y : ℝ)/2^(f+1) - x| ≤ 1/2^(f+1)) :
    |(round y : ℝ)/2^f - x| ≤ 1/2^f := by
  have hr : 2 * (round y : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 * (round y : ℝ) + 1 := by
    exact_mod_cast (show 2 * round y ≤ y ∧ y ≤ 2 * round y + 1 by unfold round; omega)
  have hp : 0 < (2:ℝ)^f := by positivity
  have hp' : 0 < (2:ℝ)^(f+1) := by positivity
  rw [div_sub' hp'.ne', abs_div, abs_of_pos hp', div_le_div_iff_of_pos_right hp',
      pow_succ, abs_le] at he
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp, abs_le]
  constructor <;> linarith

def Accurate (p : ℕ) (E : Encoder) : Prop :=
  ∀ (G : Gate EdgeSpace) (a b : EdgeSpace),
    |((E G a b).1 : ℝ)/2^(p+2) - (G.val a b).re| ≤ 1/2^(p+2) ∧
    |((E G a b).2 : ℝ)/2^(p+2) - (G.val a b).im| ≤ 1/2^(p+2)

def convertCode (c : Code) : Code :=
  fun a b => (round (c a b).1, round (c a b).2)

def convert (E : Encoder) : Encoder := fun G => convertCode (E G)

theorem close (h : Accurate p E) : Close p (convert E) := by
  apply close_of_components
  intro G a b
  rw [abs_sub_comm, abs_sub_comm (G.val a b).im]
  exact ⟨round_error (h G a b).1, round_error (h G a b).2⟩

theorem measurable_convert (h : Measurable E) : Measurable (convert E) :=
  (measurable_of_countable convertCode).comp h

/-- The transformation can be carried out directly on integer layers. -/
def convertLayers (ls : Layers L) : Layers L :=
  ls.map (List.map fun g => (g.1, g.2.1, convertCode g.2.2))

theorem convert_coded (E : Encoder) (U : Gates L d) :
    convertLayers (coded E U) = coded (convert E) U := by
  simp only [convertLayers, coded, List.map_map, Function.comp_def]
  rfl

/-- Magnitude bits only. An additional bit can hold the sign. -/
theorem raw_bits (hx : |x| ≤ 1) (he : |(y : ℝ)/2^(f+1) - x| ≤ 1/2^(f+1)) :
    y.natAbs < 2^(f+2) := by
  have hp : 0 < (2:ℝ)^(f+1) := by positivity
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp] at he
  have hm : |(2:ℝ)^(f+1)*x| ≤ (2:ℝ)^(f+1) := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le hx
  have hy : |(y : ℝ)| ≤ (2 : ℝ)^(f+1) + 1 := by
    rw [abs_le] at he hm ⊢
    constructor <;> linarith
  rw [← Int.cast_abs, ← Int.cast_natAbs] at hy
  have h : y.natAbs ≤ 2^(f+1) + 1 := by exact_mod_cast hy
  apply h.trans_lt
  rw [pow_succ 2 (f+1)]
  have h' : 1 < (2:ℕ)^(f+1) := Nat.one_lt_pow (by omega) (by decide)
  omega

theorem gate_bits (h : Accurate p E) (G : Gate EdgeSpace) (a b : EdgeSpace) :
    max (E G a b).1.natAbs (E G a b).2.natAbs < 2^(p+3) := by
  have hu := unitary_entry_norm_le_one G a b
  exact max_lt (raw_bits ((Complex.abs_re_le_norm _).trans hu) (h G a b).1)
    (raw_bits ((Complex.abs_im_le_norm _).trans hu) (h G a b).2)

theorem noise_bits (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (he : |(y : ℝ)/2^(b+1) - γ| ≤ 1/2^(b+1)) :
    y.natAbs < 2^(b+2) := raw_bits (by rw [abs_of_nonneg h0]; exact h1) he

theorem floor_error (f : ℕ) (x : ℝ) :
    |(⌊x * 2^f⌋ : ℝ)/2^f - x| ≤ 1/2^f := by
  have hp : 0 < (2 : ℝ)^f := by positivity
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp, abs_le]
  constructor <;> linarith [Int.floor_le (x * 2^f), Int.lt_floor_add_one (x * 2^f)]

theorem floor_accurate (p : ℕ) : Accurate p (encode (p+1)) := by
  intro G a b
  exact ⟨floor_error (p+2) _, floor_error (p+2) _⟩

theorem measurable_floor (r : ℕ) : Measurable (encode r) := by
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  have hc : Continuous (fun G : Gate EdgeSpace => G.val a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  exact (((Complex.continuous_re.comp hc).measurable.mul measurable_const).floor).prodMk
    (((Complex.continuous_im.comp hc).measurable.mul measurable_const).floor)

theorem inhabited_inputs (p b : ℕ) (γ : ℝ) :
    ∃ (E : Encoder) (y : ℤ), Measurable E ∧ Accurate p E ∧
      |(y:ℝ)/2^(b+1)-γ| ≤ 1/2^(b+1) :=
  ⟨encode (p+1), ⌊γ * 2^(b+1)⌋, measurable_floor _, floor_accurate _, floor_error _ _⟩

section Bits
open Paper.Seeded.BinaryCost

/-- Read the sign and the low magnitude bit, advance the stream, and add a
carry for negative odd numbers. This implements Euclidean division even
for a zero magnitude with negative sign or high zero padding. -/
def shift (k : ℕ) (v : Signed) : Run Signed :=
  let a := plus k v.mag.tail [] (v.neg && v.mag.headI)
  ⟨⟨v.neg, a.val⟩, a.ops + 4⟩

theorem shift_spec {k : ℕ} (v : Signed) (h : value v.mag < 2^(k+1)) :
    (shift k v).val.denote = round v.denote ∧ (shift k v).ops = 16*k + 5 := by
  constructor
  · have hm := plus_spec (tail_lt h) (show value [] < 2^k from Nat.two_pow_pos _)
      (v.neg && v.mag.headI)
    have hs := value_split v.mag
    unfold shift Signed.denote round
    simp only [hm, show BinaryCost.value [] = 0 from rfl, Nat.add_zero]
    cases hn : v.neg <;> cases ha : v.mag.headI <;> simp [hn, ha] at hs ⊢ <;> omega
  · simp only [shift, plus_ops]

theorem round_cost {k : ℕ} (h : y.natAbs < 2^(k+1)) :
    (shift k (reprInt y)).val.denote = round y ∧ (shift k (reprInt y)).ops = 16*k+5 := by
  simpa only [reprInt_denote] using
    shift_spec (k := k) (reprInt y) (by simp only [reprInt, value_bits]; exact h)

end Bits

end Paper.Seeded.ColumnOracle
