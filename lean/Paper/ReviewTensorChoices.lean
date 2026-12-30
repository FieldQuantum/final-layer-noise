import Paper.ReviewTensorGrid
import Paper.OracleInputLog

/-!
# A finite common-grid classifier for SM section 2

Arbitrary dyadic threshold replies need not already use the sampling grid.
One extra bit of requested accuracy permits the existing signed adapter
followed by clipping and a running maximum entirely on integers.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer

open Paper.OracleInput

variable {n m M : ℕ} {ε : ℝ}

theorem grid_error (hn : 0 < n) (hε : 0 < ε) (hM : 1 ≤ ε * M) :
    1 / (2 : ℝ)^bits n M ≤ ε / (16 * n) := by
  rw [le_div_iff₀ (by positivity)]
  have h := coin_budget n hε hM
  rw [div_eq_mul_inv] at h ⊢
  linarith

theorem label_bits (hn : 0 < n) (hm : 0 < m) (hε : 0 < ε) (hε' : ε ≤ 1) :
    (bits (n*m) ⌈1/ε⌉₊ : ℝ) ≤
      6 + (Real.log ((n:ℝ)/ε) + Real.log m) / Real.log 2 := by
  have h := bits_log (Nat.mul_pos hn hm) hε hε'
  rw [Nat.cast_mul, mul_div_right_comm,
    Real.log_mul (by positivity) (by positivity)] at h
  exact h

def clipped (b : ℕ) (x : Dyad) : ℕ := min (2^b) (quantize b x).toNat

def counters (b : ℕ) (x : Fin m → Dyad) (j : Fin m) : ℕ :=
  (Iic j).sup' nonempty_Iic fun i => clipped b (x i)

theorem counters_le (b : ℕ) (x : Fin m → Dyad) (j : Fin m) :
    counters b x j ≤ 2^b := sup'_le _ _ (fun _ _ => min_le_left _ _)

theorem clipped_eq (b : ℕ) (x : Dyad) :
    (clipped b x : ℝ) / 2^b = clip ((quantize b x : ℝ) / 2^b) := by
  have hp : 0 < (2 : ℝ)^b := by positivity
  rw [clipped, Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat,
    ← min_div_div_right hp.le, div_self hp.ne', clip]
  rcases le_total (quantize b x) 0 with h | h
  · rw [Int.toNat_of_nonpos h, Nat.cast_zero, zero_div, min_eq_right zero_le_one]
    exact (max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hp.le))).symm
  · have he : ((quantize b x).toNat : ℝ) = quantize b x := by
      exact_mod_cast Int.toNat_of_nonneg h
    rw [he, max_eq_right (le_min zero_le_one
      (div_nonneg (by exact_mod_cast h) hp.le))]

theorem counters_eq (b : ℕ) (x : Fin m → Dyad) :
    fractions b (counters b x) = repair (fun i => (quantize b (x i) : ℝ)/2^b) := by
  funext j
  apply le_antisymm
  · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' (nonempty_Iic (a := j))
      (fun i => clipped b (x i))
    rw [fractions, counters, he, clipped_eq]
    exact le_sup' (fun i => clip ((quantize b (x i) : ℝ)/2^b)) hi
  · unfold repair
    refine sup'_le _ _ ?_
    intro i hi
    rw [← clipped_eq, fractions]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (le_sup' (fun i => clipped b (x i)) hi)) (by positivity)

variable {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y]

def wordWeight (b : ℕ) (x : V → Fin m → Dyad) (j : V → Fin (m+1)) : ℝ :=
  ((univ.filter fun u : V → Fin (2^b) =>
    readWord (fun i => counters b (x i)) u = j).card : ℝ) / Fintype.card (V → Fin (2^b))

theorem wordWeight_eq (b : ℕ) (x : V → Fin m → Dyad) :
    wordWeight b x = law (independent V) (choices
      (fun i => repair (fun j => (quantize b (x i j) : ℝ) / 2^b))) := by
  funext j
  simp_rw [← counters_eq b (x _)]
  exact (word_choices _ _).symm

/-- One word and m comparisons per site. Any later rounded or exact
computation is a common stochastic kernel in the coupling term. -/
theorem word_budget (hn : 0 < Fintype.card V) (hm : 0 < m)
    (hε : 0 < ε) (hM : 1 ≤ ε * M) {F : V → Fin m → ℝ}
    (ho : ∀ i, Monotone (F i)) (hr : ∀ i j, F i j ∈ Set.Icc (0 : ℝ) 1)
    (x : V → Fin m → Dyad)
    (hx : ∀ i j, Valid (bits (Fintype.card V * m) M + 1) (F i j) (x i j))
    (A : (V → Fin (m+1)) → Y → ℝ)
    {K : (V → Fin (m+1)) → Y → ℝ} (hK : Stochastic K) :
    tv (push (law (independent V) (choices F)) A)
      (push (wordWeight (bits (Fintype.card V * m) M) x) K)
        ≤ (∑ a, law (independent V) (choices F) a * tv (A a) (K a)) + ε/16 := by
  rw [wordWeight_eq]
  refine labels_budget hn hε.le ho hr ?_ A hK
  intro i j
  have h := grid_error (Nat.mul_pos hn hm) hε hM
  rw [Nat.cast_mul, ← mul_assoc] at h
  exact (hx i j).quantized.trans h

end
end Paper.ReviewTensor
