import Paper.Seeded.ProductKernel
import Paper.Seeded.Readout

/-!
# Finite precision for independent product readout

At a fixed common mask, each local action is binary conditional on the
retained string. We round the probability of returning false directly
and use its complement for true. Thus each local action takes one b-bit
word. Unlike the five-label implementation of SM S7, this version requires
a conditional binary threshold for each possible retained bit. The mask
and the retained draws have separate rounding budgets.
-/

set_option autoImplicit false
namespace Paper.Seeded.ProductRounding

open Finset FinalLayer Paper.Seeded.ChannelsConcrete Paper.Seeded.FinitePrecision Paper.Seeded.ProductKernel
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

/-- The rounded local kernel is evaluated after fixing the mask. -/
def roundedBit (M : V → QubitChannel) (g : ℝ) (b : ℕ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) (i : V) : Bool → ℝ :=
  bit (down b (localLaw M g S z i false))

def rounded (M : V → QubitChannel) (g : ℝ) (b : ℕ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) (x : V → Bool) : ℝ :=
  ∏ i, roundedBit M g b S z i (x i)

theorem rounded_probability (M : V → QubitChannel) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hle : ∀ i, g ≤ gammaEff (M i)) (b : ℕ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) (i : V) :
    (∀ x, 0 ≤ roundedBit M g b S z i x) ∧ ∑ x, roundedBit M g b S z i x = 1 := by
  obtain ⟨hp,hs⟩ := local_probability M hg hg' hle S z i
  rw [Fintype.sum_bool] at hs
  obtain ⟨h0,h1,_⟩ := down_bounds b (hp false)
  refine ⟨?_, by simp [roundedBit, Fintype.sum_bool, bit]⟩
  intro x
  cases x
  · exact h0
  · exact sub_nonneg.mpr (h1.trans (by linarith [hp true]))

theorem stochastic (M : V → QubitChannel) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hle : ∀ i, g ≤ gammaEff (M i)) (b : ℕ) (S : Finset V) :
    Stochastic (rounded M g b S) := by
  constructor
  · exact fun z x => prod_nonneg fun i _ => (rounded_probability M hg hg' hle b S z i).1 (x i)
  · intro z
    unfold rounded
    rw [← Fintype.prod_sum (roundedBit M g b S z)]
    exact prod_eq_one fun i _ => (rounded_probability M hg hg' hle b S z i).2

/-- At one site the two laws overlap on the rounded mass of false and
the unrounded mass of true. -/
theorem bit_overlap (M : V → QubitChannel) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hle : ∀ i, g ≤ gammaEff (M i)) (b : ℕ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) (i : V) :
    1 - 1 / 2 ^ b ≤ ∑ x, min (localLaw M g S z i x) (roundedBit M g b S z i x) := by
  obtain ⟨hp,hs⟩ := local_probability M hg hg' hle S z i
  obtain ⟨_,hd,he⟩ := down_bounds b (hp false)
  rw [Fintype.sum_bool] at hs ⊢
  have ht : localLaw M g S z i true ≤ 1 - down b (localLaw M g S z i false) := by linarith
  simp only [roundedBit, bit, Bool.false_eq_true, ↓reduceIte, min_eq_left ht, min_eq_right hd]
  linarith [le_abs_self (localLaw M g S z i false - down b (localLaw M g S z i false))]

/-- The product of the one-site overlaps gives common mass. The resulting
bound holds for each mask and each retained string, including zero-mass ones. -/
theorem tv_le (M : V → QubitChannel) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hle : ∀ i, g ≤ gammaEff (M i)) (b : ℕ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) :
    tv (kernel M g S z) (rounded M g b S z) ≤ (Fintype.card V : ℝ) * (1 / 2 ^ b) := by
  let r (i : V) (x : Bool) := min (localLaw M g S z i x) (roundedBit M g b S z i x)
  have hr (i : V) (x : Bool) : 0 ≤ r i x :=
    le_min ((local_probability M hg hg' hle S z i).1 x)
      ((rounded_probability M hg hg' hle b S z i).1 x)
  have hc (x : V → Bool) :
      (∏ i, r i (x i)) ≤ kernel M g S z x ∧ (∏ i, r i (x i)) ≤ rounded M g b S z x :=
    ⟨prod_le_prod (fun i _ => hr i _) (fun _ _ => min_le_left _ _),
     prod_le_prod (fun i _ => hr i _) (fun _ _ => min_le_right _ _)⟩
  refine (Paper.Seeded.Readout.common_mass ((ProductKernel.stochastic M hg hg' hle S).2 z)
    ((stochastic M hg hg' hle b S).2 z) hc).trans ?_
  rw [← Fintype.prod_sum r]
  have h0 : 0 ≤ 1 - 1 / (2:ℝ) ^ b :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < (2:ℝ) ^ b)).mpr
      (by rw [one_mul]; exact one_le_pow₀ (by norm_num)))
  have hl : (1 - 1 / (2:ℝ) ^ b) ^ Fintype.card V ≤ ∏ i, ∑ x, r i x := by
    rw [← card_univ, ← prod_const]
    exact prod_le_prod (fun _ _ => h0) (fun i _ => bit_overlap M hg hg' hle b S z i)
  refine (sub_le_sub_left hl _).trans ((Paper.Seeded.Readout.bernoulli _ h0).trans_eq ?_)
  rw [sub_sub_cancel]

/-- The integer threshold only needs the erased flag and, for a retained
site, its input bit. The local law already incorporates the extra loss. -/
def threshold (M : V → QubitChannel) (g : ℝ) (b : ℕ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) (i : V) : ℕ :=
  ⌊localLaw M g S z i false * 2^b⌋₊

theorem threshold_le (M : V → QubitChannel) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hle : ∀ i, g ≤ gammaEff (M i)) (b : ℕ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) (i : V) : threshold M g b S z i ≤ 2^b := by
  obtain ⟨hp,hs⟩ := local_probability M hg hg' hle S z i
  rw [Fintype.sum_bool] at hs
  have h : (threshold M g b S z i : ℝ) ≤ 2 ^ b :=
    (Nat.floor_le (mul_nonneg (hp false) (by positivity))).trans
      (mul_le_of_le_one_left (by positivity) (by linarith [hp true]))
  exact_mod_cast h

/-- All randomness after the thresholds have been supplied consists of
one independent b-bit word per site. -/
def draw {b : ℕ} (k : V → ℕ) (seed : V → Fin (2^b)) (i : V) : Bool :=
  decide (k i ≤ (seed i).val)

theorem word_law (M : V → QubitChannel) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hle : ∀ i, g ≤ gammaEff (M i)) (b : ℕ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) (i : V) (x : Bool) :
    let k := threshold M g b S z i
    ((univ.filter fun u : Fin (2^b) => decide (k ≤ u.val) = x).card : ℝ) / 2^b =
      roundedBit M g b S z i x := by
  intro k
  have h : ((univ.filter fun u : Fin (2^b) => decide (k ≤ u.val) = false).card : ℝ) /
      2^b = down b (localLaw M g S z i false) := by
    simp only [decide_eq_false_iff_not, not_le]
    rw [Paper.Seeded.IntegerQuery.word_count (show k ≤ 2^b from threshold_le M hg hg' hle b S z i)]
    rfl
  cases x
  · exact h
  · have hc := filter_card_add_filter_neg_card_eq_card (s := univ)
      (fun u : Fin (2^b) => decide (k ≤ u.val) = false)
    simp only [Bool.not_eq_false, card_univ, Fintype.card_fin] at hc
    change _ = 1 - down b (localLaw M g S z i false)
    rw [← h, eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, hc,
      Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

/-- The finite uniform seed array induces exactly the rounded conditional
law, with no positivity requirement on the probability of this mask. -/
theorem seed_law (M : V → QubitChannel) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hle : ∀ i, g ≤ gammaEff (M i)) (b : ℕ) (S : Finset V)
    (z : ↥(univ \ S) → Bool) (x : V → Bool) :
    let k := threshold M g b S z
    ((univ.filter fun seed : V → Fin (2^b) => draw k seed = x).card : ℝ) /
      Fintype.card (V → Fin (2^b)) = rounded M g b S z x := by
  intro k
  let p (i : V) (u : Fin (2^b)) := decide (k i ≤ u.val) = x i
  have hc : (univ.filter fun seed : V → Fin (2^b) => draw k seed = x).card =
      ∏ i, (univ.filter (p i)).card := by
    have he : (univ.filter fun seed : V → Fin (2^b) => draw k seed = x) =
        univ.filter (fun seed => ∀ i, p i (seed i)) := by
      ext seed
      simp only [mem_filter, funext_iff, draw, p]
    rw [he, ← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypePiEquivPi (p := p)), Fintype.card_pi]
    exact prod_congr rfl (fun i _ => Fintype.card_subtype (p i))
  rw [hc, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib, rounded]
  apply prod_congr rfl
  intro i _
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact word_law M hg hg' hle b S z i (x i)

end
end Paper.Seeded.ProductRounding
