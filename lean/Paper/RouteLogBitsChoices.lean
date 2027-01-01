import Paper.RouteLogBitsWidth
import Paper.ReviewTensorChoices

/-!
# A single Boolean block for all categorical comparisons

This version takes the actual input field lengths. The signed adapters
may receive different denominators at every site and every cut.
The upper and lower fibers below are integers before any normalization.
-/
set_option autoImplicit false
namespace Paper.RouteLogBits
open Finset FinalLayer Paper.ReviewTensor
open Paper.OracleInput (Dyad Valid Encoded adapt adapt_spec bits)
open Paper.LabelWords (empirical)

variable {b m : ℕ} {V Y : Type} {ε : ℝ}

def adaptedCuts (b : ℕ) (A : Fin m → ℕ) (x : Fin m → Dyad) (j : Fin m) : ℕ :=
  (Iic j).sup' nonempty_Iic (fun i => OracleInput.clip b (adapt (A i) b (x i)).1)

def classify (A : Fin m → ℕ) (x : Fin m → Dyad) (r : Block b) : Fin (m+1) :=
  pick (adaptedCuts b A x) (word b r).val

theorem adapted_eq (b : ℕ) {A : Fin m → ℕ} {x : Fin m → Dyad}
    (hx : ∀ i, Encoded (A i) (x i)) :
    adaptedCuts b A x = counters b x := by
  funext j
  have h (i) : OracleInput.clip b (adapt (A i) b (x i)).1 = clipped b (x i) := by
    rw [(adapt_spec (hx i) b).1,OracleInput.clip,clipped,min_comm]
  simp only [adaptedCuts,counters,h]

/-- Endpoint and repeated cuts are permitted. The two complementary
test counts sum to the full block size for every cut, regardless of how
the original answers were ordered. -/
theorem cut_counts (b : ℕ) (A : Fin m → ℕ) (x : Fin m → Dyad) :
    let c := adaptedCuts b A x
    Monotone c ∧ ∀ j, c j ≤ 2^b ∧
      (univ.filter fun r : Block b => (classify A x r).val ≤ j.val).card = c j ∧
      (univ.filter fun r : Block b => j.val < (classify A x r).val).card = 2^b - c j := by
  intro c
  have hm : Monotone c := fun i j hij => sup'_mono _ (Iic_subset_Iic.mpr hij) _
  refine ⟨hm,fun j => ?_⟩
  have hc : c j ≤ 2^b := sup'_le _ _ (fun _ _ => OracleInput.clip_le _ _)
  have he (r : Block b) : (classify A x r).val ≤ j.val ↔ (word b r).val < c j :=
    pick_le hm _ j
  have he' (r : Block b) : j.val < (classify A x r).val ↔ c j ≤ (word b r).val :=
    not_le.symm.trans ((not_congr (he r)).trans not_lt)
  simp_rw [he,he']
  exact ⟨hc,threshold_counts hc⟩

/-- Each cumulative probability on the actual Boolean tape attains the
requested tolerance with a single guard digit on the input replies. -/
theorem cut_precision {A : Fin m → ℕ} {x : Fin m → Dyad} {F : Fin m → ℝ}
    (hx : ∀ i, Encoded (A i) (x i)) (hf : Monotone F)
    (hr : ∀ i, F i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i, Valid (b+1) (F i) (x i))
    (j : Fin m) :
    |F j - ((univ.filter fun r : Block b =>
      (classify A x r).val ≤ j.val).card:ℝ) / 2^b| ≤ 1/2^b := by
  rw [((cut_counts b A x).2 j).2.1,adapted_eq b hx,← fractions,counters_eq]
  exact repair_error hf hr (fun i => (hv i).quantized) j

variable [Fintype V] [DecidableEq V]

theorem classifier_law (b : ℕ) {A : V → Fin m → ℕ} {x : V → Fin m → Dyad}
    (hx : ∀ i j, Encoded (A i j) (x i j)) :
    empirical (fun r : Blocks V b => fun i => classify (A i) (x i) (r i)) =
      wordWeight b x := by
  simp only [classify,fun i => adapted_eq b (hx i)]
  exact block_law (b := b) (fun u => readWord (fun i => counters b (x i)) u)

/-- Fixed label count, one Boolean block per site and the exact label
distribution in the retained error term. -/
theorem classifier_budget [Fintype Y] (hn : 0 < Fintype.card V) (hm : 0 < m)
    (he : 0 < ε) (he' : ε ≤ 1)
    {A : V → Fin m → ℕ} {x : V → Fin m → Dyad} {F : V → Fin m → ℝ}
    (hx : ∀ i j, Encoded (A i j) (x i j)) (hf : ∀ i, Monotone (F i))
    (hr : ∀ i j, F i j ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ i j, Valid (bits (Fintype.card V * m) ⌈1/ε⌉₊ + 1) (F i j) (x i j))
    (P : (V → Fin (m+1)) → Y → ℝ)
    {K : (V → Fin (m+1)) → Y → ℝ} (hK : Stochastic K) :
    let n := Fintype.card V
    let b := bits (n*m) ⌈1/ε⌉₊
    let p := law (independent V) (choices F)
    let q := empirical (fun r : Blocks V b => fun i => classify (A i) (x i) (r i))
    Fintype.card (Blocks V b) = 2^(n*b) ∧
    4 + (Real.log ((n:ℝ)/ε) + Real.log m) / Real.log 2 < (b:ℝ) ∧
    (b:ℝ) ≤ 6 + (Real.log ((n:ℝ)/ε) + Real.log m) / Real.log 2 ∧
    tv (push p P) (push q K) ≤ (∑ a, p a * tv (P a) (K a)) + ε/16 := by
  intro n b p q
  obtain ⟨hl,hu⟩ := CyclePrecision.inverse_parameter he he'
  have h := length_interval (Nat.mul_pos hn hm) he hl hu
  rw [Nat.cast_mul,mul_div_right_comm,Real.log_mul (by positivity) (by positivity)] at h
  refine ⟨blocks_card b,h.1,h.2,?_⟩
  unfold q
  rw [classifier_law b hx]
  exact word_budget hn hm he hl hf hr x hv P hK

end Paper.RouteLogBits
