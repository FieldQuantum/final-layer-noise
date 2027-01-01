import Paper.EffectWidth
import Paper.OracleInputAdapter

/-!
# Dyadic oracle for single-site readout effects

The four replies may carry different exponents. They need no positivity or
spectral promise apart from the component errors relative to the true effect.
-/
set_option autoImplicit false
namespace Paper.EffectPrecision
open Finset FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.OracleInput

structure RawEffect where
  tl : Dyad
  br : Dyad
  re : Dyad
  im : Dyad

namespace RawEffect

variable {A k : ℕ} {z : RawEffect} {M : QubitChannel}

def Encodes (A : ℕ) (z : RawEffect) : Prop :=
  Encoded A z.tl ∧ Encoded A z.br ∧ Encoded A z.re ∧ Encoded A z.im

def Answers (k : ℕ) (M : QubitChannel) (z : RawEffect) : Prop :=
  Valid k (effect0 M 0 0).re z.tl ∧ Valid k (effect0 M 1 1).re z.br ∧
    Valid k (effect0 M 0 1).re z.re ∧ Valid k (effect0 M 0 1).im z.im

def read (A k : ℕ) (z : RawEffect) : Code × ℕ :=
  let a := adapt A k z.tl
  let b := adapt A k z.br
  let x := adapt A k z.re
  let y := adapt A k z.im
  (⟨a.1,b.1,x.1,y.1⟩, (A + a.2) + (A + b.2) + (A + x.2) + (A + y.2))

def budget (A k : ℕ) := 4 * (A + adaptCost A k)

def data (k : ℕ) (z : RawEffect) : Code :=
  ⟨quantize k z.tl,quantize k z.br,quantize k z.re,quantize k z.im⟩

theorem read_spec (h : Encodes A z) (k : ℕ) :
    (read A k z).1 = data k z ∧ (read A k z).2 ≤ budget A k := by
  obtain ⟨e₁,h₁⟩ := adapt_spec h.1 k
  obtain ⟨e₂,h₂⟩ := adapt_spec h.2.1 k
  obtain ⟨e₃,h₃⟩ := adapt_spec h.2.2.1 k
  obtain ⟨e₄,h₄⟩ := adapt_spec h.2.2.2 k
  simp only [read, data, budget, e₁,e₂,e₃,e₄, true_and]
  omega

theorem Answers.valid (h : Answers (k+1) M z) : (data k z).Valid M k :=
  ⟨h.1.quantized,h.2.1.quantized,h.2.2.1.quantized,h.2.2.2.quantized⟩

theorem read_valid (hz : Encodes A z) (h : Answers (k+1) M z) :
    (read A k z).1.Valid M k := (read_spec hz k).1.symm ▸ h.valid

noncomputable def witness (k : ℕ) (u : ℝ) : Dyad := (⌊u * 2^k⌋,k)

theorem witness_valid (k : ℕ) (u : ℝ) : Valid k u (witness k u) := by
  have h : (0 : ℝ) < 2 ^ k := by positivity
  change |u - (⌊u * 2^k⌋:ℝ) / 2^k| ≤ 1/2^k
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h).mpr (Int.floor_le _))),
      sub_le_iff_le_add, ← add_div, le_div_iff₀ h, add_comm]
  exact (Int.lt_floor_add_one _).le

theorem witness_encoded (k : ℕ) {u : ℝ} (h : |u| ≤ 2) :
    Encoded (k+2) (witness k u) := by
  refine ⟨Code.bound_word h (witness_valid k u),?_⟩
  exact lt_trans (by change k < k+2; omega) (Nat.lt_two_pow_self (n := k+2))

theorem exists_answers (k : ℕ) (M : QubitChannel) :
    ∃ z, Answers k M z ∧ Encodes (k+2) z := by
  refine ⟨⟨witness k _,witness k _,witness k _,witness k _⟩,
    ⟨witness_valid k _,witness_valid k _,witness_valid k _,witness_valid k _⟩,?_⟩
  exact ⟨witness_encoded k ((Complex.abs_re_le_norm _).trans (Code.entry_le M 0 0)),
    witness_encoded k ((Complex.abs_re_le_norm _).trans (Code.entry_le M 1 1)),
    witness_encoded k ((Complex.abs_re_le_norm _).trans (Code.entry_le M 0 1)),
    witness_encoded k ((Complex.abs_im_le_norm _).trans (Code.entry_le M 0 1))⟩

end RawEffect
end Paper.EffectPrecision
