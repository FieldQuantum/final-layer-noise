import Paper.TensorChainBudget

/-! Size parameters for the bit implementation. Widths below concern unsigned
magnitudes. A signed coordinate can be stored by appending one sign bit. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Paper.Circuit Paper.TensorChain

/-- Uniform bond bound. Clipping at L applies also to a full-history branch. -/
def stripDim (L d w : ℕ) : ℕ := 4^((d+1)*min L (w+2*d+1))

def bondBits (L d : ℕ) : ℕ := 2*(d+1)*L

/-- A dot product contributes one carry bit and a log-dimension term. The
last contribution is for the boundary. The physical gates are counted once. -/
def eventBits (L d r : ℕ) : ℕ :=
  (L+1)*(bondBits L d+1) + L*(L+d+1) + (2*(r+2)+2)*(d*(L*L))

/-- Uniform data, index and counter width, including space for products of
coordinates in the implementation of a Gaussian integer multiplication. -/
def width (L d r b : ℕ) : ℕ := 128*(d+1)*(L+1)^2*(r+b+1)

def opCost (W : ℕ) : ℕ := 16384 * (W+1)^2

def wordBudget (L d w : ℕ) : ℕ :=
  65536*(L+d+1)^14*(stripDim L d w+1)^2

def queryBudgetBits (D L d r b : ℕ) : ℕ :=
  2^28*(L+d+1)^8*(D+1)^2*(width L d r b+1)^2

def sampleBudget (D L d r b : ℕ) : ℕ :=
  2^40*(L+d+1)^16*(D+1)^2*(width L d r b+1)^2

theorem dim_le_stripDim {L : ℕ} (w d : ℕ) (i : Site L) :
    dim w d i ≤ stripDim L d w := by
  rw [stripDim, pow_mul, dim]
  exact Nat.pow_le_pow_right (by positivity) (le_min (height_le_L _ _ _) (height_le _ _ _))

theorem stripDim_bits (L d w : ℕ) : stripDim L d w ≤ 2^(bondBits L d) := by
  rw [stripDim, bondBits, pow_mul, pow_mul, pow_mul]
  exact Nat.pow_le_pow_right (by positivity) (min_le_left _ _)

/-- The operation counter is instrumentation. It fits even if retained. -/
def counterBits (L d : ℕ) : ℕ := 16+(L+d+1)*14+(bondBits L d+1)*2

theorem width_margin (L d r b : ℕ) :
    2*(eventBits L d r + b+2 + counterBits L d + r+b+L+d+5)+5 < width L d r b := by
  unfold width eventBits counterBits bondBits
  zify
  apply sub_pos.mp
  ring_nf
  positivity

theorem wordBudget_counter (L d w : ℕ) : wordBudget L d w ≤ 2^(counterBits L d) := by
  have h : stripDim L d w + 1 ≤ 2^(bondBits L d+1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add (stripDim_bits _ _ _) (Nat.one_le_two_pow)
  rw [wordBudget, counterBits, pow_add, pow_add, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left
    (Nat.lt_two_pow_self (n := L+d+1)).le _)) (Nat.pow_le_pow_left h _)

theorem wordBudget_bits (L d w r b : ℕ) : wordBudget L d w < 2^(width L d r b) := by
  apply (wordBudget_counter _ _ _).trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  have h := width_margin L d r b
  omega

theorem queryBudgetBits_bound (D L d r b : ℕ) :
    queryBudget D L d * opCost (width L d r b) ≤ queryBudgetBits D L d r b := by
  unfold queryBudget opCost queryBudgetBits
  rw [show ∀ a c p : ℕ, 4096*a*c*(16384*p) = 4096*16384*a*c*p by intros; ring]
  gcongr
  decide

theorem sampleBudget_bound (L d w r b : ℕ) :
    wordBudget L d w * opCost (width L d r b) ≤ sampleBudget (stripDim L d w) L d r b := by
  unfold wordBudget opCost sampleBudget
  rw [show ∀ a c p : ℕ, 65536*a*c*(16384*p) = 65536*16384*a*c*p by intros; ring]
  gcongr
  · decide
  · omega
  · decide

end Paper.TensorCost
