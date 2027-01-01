import Paper.TensorCostBudget
import Paper.TensorChainDigits
import Paper.SeedSampler

/-!
# Width of addresses and of the mixed-radix reader

Use an indexed RAM charging for all address and data bits. One gate record
has four site coordinates, 32 signed coordinates and a constant number of
handles. The allocation below allows 256 words per gate and per site, plus
scratch and even one matrix per column. The forward loop can instead retain
just two vectors. To cover temporarily allocated lists, we allow 64 more
fresh locations per charged step, without relying on garbage collection.
-/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset Paper.Circuit Paper.TensorChain Paper.IntegerQuery

variable {L d w r b : ℕ}

/-- Input width of any arithmetic primitive. Double-width temporaries fit in
the advertised width, including the high carry and the sign. -/
def digitsIn (L d r b : ℕ) : ℕ :=
  eventBits L d r + b+2 + counterBits L d + 2*r+b+L+d+5

theorem digits_margin (L d r b : ℕ) : 2*digitsIn L d r b+5 < width L d r b :=
  by
    unfold width digitsIn eventBits counterBits bondBits
    zify
    apply sub_pos.mp
    ring_nf
    positivity
theorem digits_lt_width (L d r b : ℕ) : digitsIn L d r b < width L d r b := by
  have := digits_margin L d r b
  omega

theorem magnitude_room (L d r b : ℕ) : eventBits L d r+b+2 < digitsIn L d r b := by
  unfold digitsIn
  omega

theorem coefficient_room (L d r b : ℕ) :
    2*(r+2)+1 < digitsIn L d r b := by
  unfold digitsIn
  omega

def cells (D L d : ℕ) : ℕ :=
  256*((d+1)*(L*L+1)+(L+1)*(D+1)^2+1)

private theorem cells_univariate (D n : ℕ) :
    cells D (n+1) (n+1) ≤ 65536*(n+1)^4*(D+1)^2 := by
  unfold cells
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem cells_le (L d w : ℕ) : cells (stripDim L d w) L d ≤ wordBudget L d w := by
  refine le_trans ?_ ((cells_univariate (stripDim L d w) (L+d)).trans ?_)
  · unfold cells
    gcongr <;> omega
  · unfold wordBudget
    gcongr
    · omega
    · decide

theorem cells_bits (L d w r b : ℕ) :
    cells (stripDim L d w) L d + 64 * wordBudget L d w < 2^digitsIn L d r b := by
  have hs := cells_le L d w
  have hc := wordBudget_counter L d w
  have hm : counterBits L d+7 ≤ digitsIn L d r b := by unfold digitsIn; omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) hm)
  rw [pow_add]
  have hp : 0 < (2:ℕ)^counterBits L d := by positivity
  omega

theorem counter_room (L d w r b : ℕ) : wordBudget L d w < 2^digitsIn L d r b := by
  have := cells_bits L d w r b
  omega

/-- An offset into consecutive blocks, with any already assigned base.
The multiplication itself is bounded by the same address limit. -/
theorem address_bound {base i j stride n cap : ℕ} (hi : i < n) (hj : j < stride)
    (hs : base + n*stride ≤ cap) :
    i*stride ≤ cap ∧ base + i*stride + j < cap := by
  have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

theorem matrix_layout (D L d : ℕ) :
    256 * ((d+1)*(L*L+1)) + (L+1)*((D+1)*(D+1))*256 ≤ cells D L d := by
  unfold cells
  rw [sq]
  nlinarith

theorem table_layout (D L d : ℕ) :
    64 * (d*(L*L)) + 16*(L*L+1) + 16*(d+1) ≤ cells D L d := by
  unfold cells
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem index_room (D L d : ℕ) : D + L*L + d*(L*L) + 4*L + 4*d + 64 ≤ cells D L d := by
  unfold cells
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- Every power, quotient and remainder in a mixed-radix lookup, including
all prefixes of the power loops. The bounds are independent of the digits. -/
structure ReaderFits (w d : ℕ) (i : Site L) (W : ℕ) : Prop where
  dimension : dim w d i < 2^W
  radix : 4^(d+1) < 2^W
  rowPowers : ∀ z ≤ height w d i, (powers (4^(d+1)) z).1 < 2^W
  timePowers : ∀ z ≤ d+1, (powers 4 z).1 < 2^W
  division : ∀ u ≤ dim w d i, ∀ m n, u/m < 2^W ∧ u/m%n < 2^W
  slot : ∀ a b : Fin (dim w d i), a.val * dim w d i + b.val < 2^W
  offsets : ∀ v : Fin L, ∀ t : Fin (d+1),
    v.val + w < 2^W ∧ v.val + d + 1 < 2^W ∧
    v.val - base w d i < 2^W ∧ t.val < 2^W

theorem reader_sizes (w d r b : ℕ) (i : Site L) (hw : w ≤ L) :
    ReaderFits w d i (digitsIn L d r b) := by
  have hc := cells_bits L d w r b
  have hi := index_room (stripDim L d w) L d
  have hd := dim_le_stripDim w d i
  have hdim : dim w d i < 2^digitsIn L d r b := by omega
  have hrad := (radix_le_dim w d i).trans_lt hdim
  refine ⟨hdim, hrad, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [powers_spec]
    exact (Nat.pow_le_pow_right (by positivity) hz).trans_lt hdim
  · intro z hz
    rw [powers_spec]
    exact (Nat.pow_le_pow_right (by positivity) hz).trans_lt hrad
  · intro u hu m n
    obtain ⟨ha, hb⟩ := digit_div_bound hu m n
    exact ⟨ha.trans_lt hdim, hb.trans_lt hdim⟩
  · intro a c
    have h := (address_bound (base := 0) a.isLt c.isLt le_rfl).2
    have hm := matrix_layout (stripDim L d w) L d
    have hp : dim w d i * dim w d i ≤
        (L+1) * ((stripDim L d w+1)*(stripDim L d w+1)) := by
      apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      gcongr <;> omega
    omega
  · intro v t
    omega

end Paper.TensorCost
