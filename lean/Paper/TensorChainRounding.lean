import Paper.TensorChainSplit

/-!
# Replacement of rounded factors in a contraction

The estimates work directly with complex entries and do not divide by
any factor, so zero entries and nonunitary approximate matrices are allowed.
-/

set_option autoImplicit false
namespace Paper.TensorChain
open Finset FinalLayer Paper.Circuit

variable {m : ℕ}

private theorem mixed_at (f g : Fin m → ℂ) (j : Fin m) (n : ℕ)
    (hn : j.val ≤ n ∧ n ≤ j.val+1) :
    (∏ k : Fin m, if k.val < n then f k else g k) =
      (∏ k ∈ Iio j, f k) * (if j.val < n then f j else g j) * ∏ k ∈ Ioi j, g k := by
  have he : univ.erase j = Iio j ∪ Ioi j := by
    ext k
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  have hd : Disjoint (Iio j) (Ioi j) := by
    rw [disjoint_left]
    exact fun _ hk hk' => lt_asymm (mem_Iio.mp hk) (mem_Ioi.mp hk')
  rw [← prod_erase_mul _ _ (mem_univ j), he, prod_union hd, mul_right_comm]
  have hl (k : Fin m) (hk : k ∈ Iio j) : (if k.val < n then f k else g k) = f k :=
    if_pos (Nat.lt_of_lt_of_le (Fin.lt_def.mp (mem_Iio.mp hk)) hn.1)
  have hr (k : Fin m) (hk : k ∈ Ioi j) : (if k.val < n then f k else g k) = g k :=
    if_neg (Nat.not_lt.mpr (hn.2.trans (mem_Ioi.mp hk)))
  rw [prod_congr rfl hl, prod_congr rfl hr]

theorem replace_factors (f g : Fin m → ℂ) :
    (∏ k, f k) - ∏ k, g k =
      ∑ j : Fin m, (∏ k ∈ Iio j, f k) * (f j - g j) * ∏ k ∈ Ioi j, g k := by
  let p (n : ℕ) := ∏ k : Fin m, if k.val < n then f k else g k
  have hm : p m = ∏ k, f k := by simp [p]
  have hz : p 0 = ∏ k, g k := by simp [p]
  rw [← hm, ← hz, ← sum_range_sub p m, sum_range]
  apply sum_congr rfl
  intro j _
  unfold p
  rw [mixed_at f g j (j.val+1) (by omega), mixed_at f g j j.val (by omega),
    if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), mul_sub, sub_mul]

theorem replace_one_at_a_time (f g : Fin m → ℂ) :
    ‖(∏ k, f k) - ∏ k, g k‖ ≤
      ∑ j : Fin m, (∏ k ∈ Iio j, ‖f k‖) * ‖f j - g j‖ * ∏ k ∈ Ioi j, ‖g k‖ := by
  rw [replace_factors]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, norm_prod, le_refl]

theorem product_error (f g : Fin m → ℂ) {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hf : ∀ j, ‖f j‖ ≤ B)
    (hg : ∀ j, ‖g j‖ ≤ B) (he : ∀ j, ‖f j - g j‖ ≤ δ) :
    ‖(∏ k, f k) - ∏ k, g k‖ ≤ m * B^(m-1) * δ := by
  apply (replace_one_at_a_time f g).trans
  apply le_trans (b := ∑ _j : Fin m, B^(m-1)*δ)
  · apply sum_le_sum
    intro j _
    have hb (u : Fin m → ℂ) (hu : ∀ k, ‖u k‖ ≤ B) (S : Finset (Fin m)) :
        ∏ k ∈ S, ‖u k‖ ≤ B^S.card := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => hu k)
    apply (mul_le_mul (mul_le_mul (hb f hf (Iio j)) (he j) (norm_nonneg _) (by positivity))
      (hb g hg (Ioi j)) (prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)).trans
    rw [mul_right_comm, ← pow_add, Fin.card_Iio, Fin.card_Ioi,
      show j.val + (m-1-j.val) = m-1 by omega]
  · simp [mul_assoc]

theorem history_count (L d : ℕ) :
    Fintype.card (Site L → WireValues d) = 2^(2*(d+1)*(L*L)) := by
  simp only [Fintype.card_fun, WireValues, Site, Qubit, Fintype.card_prod, Fintype.card_fin]
  rw [pow_mul 2 (2*(d+1)) (L*L), pow_mul 2 2 (d+1)]
  rfl

end Paper.TensorChain
