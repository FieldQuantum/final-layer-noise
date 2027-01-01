import Paper.ReviewTensorRounding
import Paper.ReviewTensorChoices
import Paper.CycleColumnsDenominator

/-!
# Error allocation for the binary implementation of the sampler

Each displayed loss is a TV cost at its own stage. Joint masses are
computed before normalization, so even a zero denominator is covered.
No assumption on an individual branch probability is used.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer

open Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.CycleColumns
open Paper.OracleInput (bits gateBits rule)
open Paper.CyclePrecision (Accurate)
open Paper.ReadoutSeeds (Table)
open Paper.FinitePrecision (normalize down down_bounds normalize_spec)

variable {n m M : ℕ} {ε : ℝ}

theorem manuscript_product (a r : Fin m → ℂ) (p : ℕ) {B : ℝ}
    (hB : 1 ≤ B) (ha : ∀ k, ‖a k‖ ≤ B) (hr : ∀ k, ‖r k‖ ≤ B)
    (he : ∀ k, ‖a k - r k‖ ≤ 1 / 2^p) :
    ‖(∏ j, a j) - ∏ j, r j‖ ≤
      (∑ j, ‖∏ k ∈ Iio j, r k‖ * ‖a j - r j‖ * ‖∏ k ∈ Ioi j, a k‖) ∧
    (∑ j, ‖∏ k ∈ Iio j, r k‖ * ‖a j - r j‖ * ‖∏ k ∈ Ioi j, a k‖) ≤
      m * B^(m-1) * (1 / 2^p) := by
  constructor
  · rw [norm_sub_rev]
    simp_rw [norm_prod, norm_sub_rev (a _)]
    exact TensorChain.replace_one_at_a_time r a
  · have hp := zero_le_one.trans hB
    have hprod (f : Fin m → ℂ) (h : ∀ i, ‖f i‖ ≤ B) (S : Finset (Fin m)) :
        ‖∏ i ∈ S, f i‖ ≤ B^S.card := by
      rw [norm_prod, ← prod_const]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i)
    apply le_trans (b := ∑ _ : Fin m, B^(m-1) * (1 / 2^p))
    · refine sum_le_sum fun j _ => ?_
      apply (mul_le_mul (mul_le_mul (hprod r hr (Iio j)) (he j)
        (norm_nonneg _) (by positivity)) (hprod a ha (Ioi j))
        (norm_nonneg _) (by positivity)).trans
      rw [mul_right_comm, ← pow_add, Fin.card_Iio, Fin.card_Ioi,
        show j.val + (m-1-j.val) = m-1 by omega]
    · simp [mul_assoc]

theorem joint_grid (hn : 0 < n) (hε : 0 < ε) (hM : 1 ≤ ε * M) :
    1 / (2 : ℝ)^(n + bits n M) ≤ ε / (8 * n * 2^n) := by
  have h := grid_error hn hε hM
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h
  rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  linarith [mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (2:ℝ)^n), show 0 ≤ (n:ℝ) * 2^n by positivity]

theorem transition_grid (hn : 0 < n) (hε : 0 < ε) (hM : 1 ≤ ε * M) (u v : ℝ) :
    let r := normalize u v
    let q := down (bits n M) r
    q ∈ Set.Icc (0 : ℝ) 1 ∧ |r-q| ≤ ε/(8*n) ∧
      tv (bit r) (bit q) ≤ ε/(8*n) := by
  intro r q
  obtain ⟨hp, hu, _⟩ := normalize_spec u v
  obtain ⟨hq, hq', he⟩ := down_bounds (bits n M) hp
  have h : |r-q| ≤ ε/(8*n) := he.trans ((grid_error hn hε hM).trans
    (div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)))
  refine ⟨⟨hq, hq'.trans hu⟩, h, ?_⟩
  rw [tv_bit, show 2*r-1-(2*q-1) = 2*(r-q) by ring, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem threshold_word {a h : ℕ} (ha : a ≤ 2^h) :
    ((univ.filter fun r : Fin (2^h) => r.val < a).card : ℝ) / 2^h = (a : ℝ)/2^h ∧
    ((univ.filter fun r : Fin (2^h) => a ≤ r.val).card : ℝ) / 2^h = 1 - (a : ℝ)/2^h := by
  have hc := filter_card_add_filter_neg_card_eq_card (s := univ)
    (fun r : Fin (2^h) => r.val < a)
  simp only [not_lt, IntegerQuery.word_count ha, card_univ, Fintype.card_fin] at hc
  constructor
  · rw [IntegerQuery.word_count ha]
  · rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← Nat.cast_add, hc, Nat.cast_pow,
      Nat.cast_ofNat, div_self (by positivity)]

variable {L d : ℕ} {σ : ℕ → Fin 4} {U : Gates σ L d} {ls : Table L}

theorem transition_budget (hL : 0 < L) (hε : 0 ≤ ε) (T : Finset (Site L)) :
    (∑ _i ∈ T, ε / (8*↑(L*L))) ≤ ε/8 := by
  have hc : T.card ≤ L*L := by simpa [Site] using card_le_univ T
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The actual binary event, for an arbitrary permitted reply at each
gate, fits the manuscript per-record tolerance. -/
theorem event_grid (hL : 0 < L) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (h : Accurate U (gateBits L d M) ls) (T : Finset (Site L))
    {w : ℕ} (hw : w ≤ L) (i : Site L) (x : Site L → Bool) (s : Bool) :
    let p := gateBits L d M
    let b := bits (L*L) M
    let y := TensorCost.bitEvent (TensorCost.digitsIn L d p b) ls T w i x s
    ‖(exactEvent U T w i x s).1 - (y.1:ℂ) / 2^TensorChain.eventExponent ls p T w i‖
      ≤ ε / (8 * ↑(L*L) * 2^(L*L)) := by
  exact (binary_event_error (m := L*L + bits (L*L) M) h T hw i x s _).1.trans
    (joint_grid (Nat.mul_pos hL hL) hε hM)

/-- The retained simulation is charged the two numerical losses separately.
The binary bound used internally is sharper by a factor of two on the
joint-mass error. -/
theorem retained_budget (hL : 0 < L) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (h : Accurate U (gateBits L d M) ls) (T : Finset (Site L)) (w : ℕ) :
    let p := born σ L d U
    let b := bits (L*L) M
    tv (marginalDist p T) ((rule ls b).law T w) ≤
      tv (marginalDist p T) (rowSampler p T w) + ε/4 + ε/8 := by
  intro p b
  have hn := Nat.mul_pos hL hL
  have hu : 1 / (2:ℝ)^b ≤ ε/(8*↑(L*L)) := (grid_error hn hε hM).trans
    (div_le_div_of_nonneg_left hε.le (by positivity) (by linarith))
  have ha := CyclePrecision.rule_accuracy (m := L*L+b) h b
  refine (RoundingBridge.tv_additive (born_nonneg _ _ _ U) (born_sum _ _ _ U)
    (rule ls b) T w).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  refine le_trans ?_ (add_le_add (record_budget hL hε.le T w) (transition_budget hL hε.le T))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  refine (FinitePrecision.window_average (born_sum _ _ _ U) ha _ i).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) hu)
  have he := joint_grid hn hε hM
  exact he.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem allocation (ε : ℝ) : ε/2 + ε/4 + ε/8 + ε/16 + ε/16 = ε := by ring

theorem combined {window contraction transition localCharge basis : ℝ}
    (hw : window ≤ ε/2) (hc : contraction ≤ ε/4) (ht : transition ≤ ε/8)
    (hl : localCharge ≤ ε/16) (hb : basis ≤ ε/16) :
    window + contraction + transition + localCharge + basis ≤ ε :=
  (add_le_add (add_le_add (add_le_add (add_le_add hw hc) ht) hl) hb).trans_eq (allocation ε)

end
end Paper.ReviewTensor
