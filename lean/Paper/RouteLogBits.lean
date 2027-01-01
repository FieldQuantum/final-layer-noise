import Mathlib.Algebra.BigOperators.Fin
import Paper.LabelWordsCore

/-!
# Fair bits for the finite-word sampler in SM S2

The sample space is a pair of arrays of Boolean digits. Binary expansion
gives a specific bijection to the two integer arrays used by the sampler.
The two arrays keep the local decisions independent of all subsequent draws.
-/
set_option autoImplicit false
namespace Paper.RouteLogBits
open Finset Paper.Circuit Paper.ReadoutSeeds Paper.LabelWords

abbrev Block (b : ℕ) := Fin b → Bool
abbrev Blocks (V : Type) (b : ℕ) := V → Block b
abbrev Tape (L b : ℕ) := Blocks (Site L) b × Blocks (Site L) b

/-- Digit zero is the least significant bit. -/
def word (b : ℕ) : Block b ≃ Fin (2^b) :=
  ((Equiv.refl (Fin b)).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

def words (V : Type) (b : ℕ) : Blocks V b ≃ (V → Fin (2^b)) :=
  (Equiv.refl V).arrowCongr (word b)

def pack (L b : ℕ) : Tape L b ≃ Seed L b :=
  (words (Site L) b).prodCongr (words (Site L) b)

variable {L b : ℕ} {V Y : Type}

theorem binary_value (r : Block b) :
    (word b r).val = ∑ j : Fin b, (r j).toNat * 2^j.val := by
  change (finFunctionFinEquiv (fun j => finTwoEquiv.symm (r j))).val = _
  rw [finFunctionFinEquiv_apply]
  refine sum_congr rfl fun j _ => ?_
  cases r j <;> rfl

/-- With positive word length, the replacement bit in the depolarizing
algorithm is precisely the high bit of the second word. -/
theorem half_word (r : Block (b+1)) :
    decide (2^(b+1)/2 ≤ (word (b+1) r).val) = r (Fin.last b) := by
  have h := (word b (fun j => r j.castSucc)).isLt
  rw [binary_value] at h
  rw [binary_value,Fin.sum_univ_castSucc,Fin.val_last,pow_succ,Nat.mul_div_cancel _ (by decide)]
  simp only [Fin.coe_castSucc]
  cases r (Fin.last b) <;> simp [h,not_le.mpr h]

theorem pack_card (L b : ℕ) :
    Fintype.card (Tape L b) = 2^(2*(L*L)*b) :=
  (Fintype.card_congr (pack L b)).trans (seed_card L b)

theorem blocks_card [Fintype V] [DecidableEq V] (b : ℕ) :
    Fintype.card (Blocks V b) = 2^(Fintype.card V * b) := by
  simp only [Blocks,Block,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    ← pow_mul,Nat.mul_comm b]

/-- The uniform mass of each tape equals the product of the fair-bit
masses for all positions, including positions the execution might skip. -/
theorem fair_mass (L b : ℕ) :
    1 / (Fintype.card (Tape L b) : ℝ) =
      ∏ _ : Bool, ∏ _ : Site L, ∏ _ : Fin b, (1/2:ℝ) := by
  rw [pack_card]
  simp only [Nat.cast_pow,Nat.cast_ofNat,prod_const,card_univ,
    Fintype.card_fin,Site,Fintype.card_prod,Fintype.card_bool,← pow_mul,one_div,inv_pow]
  rw [show b * (L*L) * 2 = 2*(L*L)*b by ring]

/-- The law of any deterministic function of the seed, including the
adaptive retained sweep, is unchanged under the explicit bit packing. -/
theorem fair_law [DecidableEq Y] (f : Seed L b → Y) :
    empirical (fun r : Tape L b => f (pack L b r)) = empirical f :=
  empirical_equiv f (pack L b)

theorem block_law [Fintype V] [DecidableEq V] [DecidableEq Y] (f : (V → Fin (2^b)) → Y) :
    empirical (fun r : Blocks V b => f (words V b r)) = empirical f :=
  empirical_equiv f (words V b)

/-- Exact integer sizes of both fibers, including thresholds zero and
the full word-space size. -/
theorem threshold_counts {a : ℕ} (ha : a ≤ 2^b) :
    (univ.filter fun r : Block b => (word b r).val < a).card = a ∧
    (univ.filter fun r : Block b => a ≤ (word b r).val).card = 2^b - a := by
  have hh : (univ.filter fun r : Block b => (word b r).val < a).card = a := by
    refine Eq.trans ?_ (IntegerQuery.word_count ha)
    exact Finset.card_bij' (fun r _ => word b r) (fun u _ => (word b).symm u)
      (fun r hr => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2⟩)
      (fun u hu => mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hu).2⟩)
      (fun r _ => (word b).symm_apply_apply r) (fun u _ => (word b).apply_symm_apply u)
  have ht := filter_card_add_filter_neg_card_eq_card (s := univ)
    (fun r : Block b => (word b r).val < a)
  simp only [not_lt,hh,card_univ,Fintype.card_congr (word b),Fintype.card_fin] at ht
  exact ⟨hh, by omega⟩

theorem threshold_law {a : ℕ} (ha : a ≤ 2^b) :
    empirical (fun r : Block b => decide (a ≤ (word b r).val)) =
      FinalLayer.bit ((a:ℝ)/2^b) := by
  funext x
  cases x
  · simp only [empirical, decide_eq_false_iff_not,not_le,(threshold_counts ha).1,
      Block,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  · simp only [empirical,decide_eq_true_eq,(threshold_counts ha).2,
      Block,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_sub ha,
      Nat.cast_pow,Nat.cast_ofNat]
    rw [sub_div,div_self (by positivity)]
    rfl

end Paper.RouteLogBits
