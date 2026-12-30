import Paper.AllToAllConditional

/-! # Sequential exposure of a uniform perfect matching

At each step choose the least unmatched vertex on the originally smaller
side. The chosen order is immaterial for the conditional identity. We
keep the actual number of crossings seen in the first j steps, prove
that it is bounded by the final count, and iterate the tower inequality. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Finset
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {W H : Finset V} {M : Finset (V × V)}

def crossingBit (H : Finset V) (e : V × V) : ℕ :=
  if e.1 ∈ H ↔ e.2 ∈ H then 0 else 1

def prefixCount : ℕ → Finset V → Finset V → Finset (V × V) → ℕ
  | 0, _, _, _ => 0
  | j+1, W, H, M =>
    if h : (W ∩ H).Nonempty then
      let x := (W ∩ H).min' h
      if h' : ∃ y ∈ W.erase x, edge x y ∈ M then
        let y := Classical.choose h'
        crossingBit H (edge x y) + prefixCount j (rest W x y) H (M.erase (edge x y))
      else 0
    else 0

omit [Fintype V] in
theorem prefixCount_step (j : ℕ) (h : (W ∩ H).Nonempty)
    {x y : V} (hx : x = (W ∩ H).min' h)
    (hy : y ∈ W.erase x) (he : edge x y ∈ M) (hp : Perfect W M) :
    prefixCount (j+1) W H M = crossingBit H (edge x y) +
      prefixCount j (rest W x y) H (M.erase (edge x y)) := by
  have ht : ∃ z ∈ W.erase x, edge x z ∈ M := ⟨y,hy,he⟩
  have hc : Classical.choose ht = y := partner_unique hp (Classical.choose_spec ht).2 he
  rw [prefixCount,dif_pos h,← hx]
  dsimp only
  rw [dif_pos ht,hc]

omit [Fintype V] in
theorem crossings_insert (H : Finset V) {e : V × V} (he : e ∉ M) :
    crossings H (insert e M) = crossingBit H e + crossings H M := by
  rw [crossings,filter_insert,crossingBit,crossings]
  split_ifs <;> first | contradiction | simp [he,add_comm]

omit [Fintype V] in
theorem prefixCount_le (j : ℕ) (hp : Perfect W M) :
    prefixCount j W H M ≤ crossings H M := by
  induction j generalizing W M with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    by_cases h : (W ∩ H).Nonempty
    · let x := (W ∩ H).min' h
      have hx : x ∈ W := (mem_inter.mp (min'_mem _ h)).1
      obtain ⟨y,hy,he⟩ := hp.partner hx
      have hp' := hp.remove he
      rw [rest_edge] at hp'
      rw [prefixCount_step j h rfl hy he hp]
      have hc := crossings_insert H (show edge x y ∉ M.erase (edge x y) by simp)
      rw [insert_erase he] at hc
      rw [hc]
      exact Nat.add_le_add_left (ih hp') _
    rw [prefixCount,dif_neg h]
    exact Nat.zero_le _

theorem smaller_preserved {x y : V}
    (hx : x ∈ W ∩ H) (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card) :
    (rest W x y ∩ H).card ≤ (rest W x y ∩ Hᶜ).card ∧
    (W ∩ H).card ≤ (rest W x y ∩ H).card + 2 := by
  have hc : x ∉ W ∩ Hᶜ := by simp [(mem_inter.mp hx).2]
  have h₁ := card_erase_add_one hx
  have h₂ : ((W ∩ H).erase x).card - 1 ≤ (((W ∩ H).erase x).erase y).card :=
    pred_card_le_card_erase
  have h₃ : (W ∩ Hᶜ).card - 1 ≤ ((W ∩ Hᶜ).erase y).card := pred_card_le_card_erase
  have h₄ : (((W ∩ H).erase x).erase y).card ≤ ((W ∩ H).erase x).card :=
    card_le_card (erase_subset _ _)
  simp only [rest,erase_inter,erase_eq_of_not_mem hc]
  omega

def exposedAvg (j : ℕ) (W H : Finset V) : ℝ :=
  pairingAvg W (fun M => (4/5:ℝ)^prefixCount j W H M)

theorem exposedAvg_zero (hw : Even W.card) (H : Finset V) :
    exposedAvg 0 W H = 1 := by simp only [exposedAvg,prefixCount,pow_zero,pairingAvg_const hw]

theorem exposedAvg_step (j : ℕ) (hw : Even W.card) (h : (W ∩ H).Nonempty) :
    let x := (W ∩ H).min' h
    exposedAvg (j+1) W H = ((W.erase x).card:ℝ)⁻¹ * ∑ y ∈ W.erase x,
      edgeFactor H (edge x y) * exposedAvg j (rest W x y) H := by
  intro x
  have hx : x ∈ W := (mem_inter.mp (min'_mem _ h)).1
  rw [exposedAvg,pairingAvg_reveal hw hx]
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [exposedAvg,← pairingAvg_mul]
  unfold pairingAvg
  congr 1
  apply sum_congr rfl
  intro M hM
  have hp := mem_pairings.mp hM
  dsimp only
  rw [prefixCount_step j h (x := x) rfl hy (mem_insert_self _ _) (hp.insert hx hy),
    erase_insert hp.no_new_edge,pow_add]
  congr 1
  unfold crossingBit edgeFactor
  split <;> norm_num

/-- Tower inequality for the finite exposure history. The smaller side
is the original H at every step, by the preserved cardinality inequality. -/
theorem exposedAvg_tower (j : ℕ) (hw : Even W.card)
    (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card) (hj : 2*(j+1) ≤ (W ∩ H).card + 1) :
    exposedAvg (j+1) W H ≤ (9/10) * exposedAvg j W H := by
  induction j generalizing W with
  | zero =>
    have h : (W ∩ H).Nonempty := card_pos.mp (by omega)
    let x := (W ∩ H).min' h
    have hx : x ∈ W ∩ H := min'_mem _ _
    have hb := (crossing_conditional hw hx hle).2.2
    rw [partner_uniform hw (mem_inter.mp hx).1] at hb
    rw [exposedAvg_step 0 hw h,exposedAvg_zero hw,mul_one]
    apply le_trans _ hb
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro y hy
    rw [exposedAvg_zero (even_rest hw (mem_inter.mp hx).1 hy),mul_one]
  | succ j ih =>
    have h : (W ∩ H).Nonempty := card_pos.mp (by omega)
    let x := (W ∩ H).min' h
    have hx : x ∈ W ∩ H := min'_mem _ _
    rw [exposedAvg_step _ hw h,exposedAvg_step j hw h,mul_left_comm (9/10)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    rw [mul_left_comm (9/10)]
    obtain ⟨hs,hc⟩ := smaller_preserved (y := y) hx hle
    exact mul_le_mul_of_nonneg_left
      (ih (W := rest W x y) (even_rest hw (mem_inter.mp hx).1 hy) hs (by omega)) (edgeFactor_nonneg _ _)

theorem exposedAvg_bound (j : ℕ) (hw : Even W.card)
    (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card) (hj : 2*j ≤ (W ∩ H).card + 1) :
    exposedAvg j W H ≤ (9/10)^j := by
  induction j with
  | zero => rw [exposedAvg_zero hw,pow_zero]
  | succ j ih =>
    rw [pow_succ']
    exact (exposedAvg_tower j hw hle hj).trans
      (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))

theorem prefix_dominates (W H : Finset V) (j : ℕ) :
    pairingAvg W (multiplier H) ≤ exposedAvg j W H := by
  unfold exposedAvg pairingAvg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro M hp
  rw [multiplier_eq]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (prefixCount_le j (mem_pairings.mp hp))

theorem normalized_crossing_bound (hw : Even W.card) (H : Finset V) :
    pairingAvg W (fun M => (4/5:ℝ)^crossings H M) ≤ (9/10)^((smaller W H + 1)/2) := by
  simp_rw [← multiplier_eq]
  rcases le_total (W ∩ H).card (W ∩ Hᶜ).card with h|h
  · rw [smaller,min_eq_left h]
    exact (prefix_dominates _ _ _).trans (exposedAvg_bound _ hw h (by omega))
  have he : multiplier H = multiplier Hᶜ := by
    funext M
    simp only [multiplier,edgeFactor_compl]
  rw [smaller,min_eq_right h,he]
  exact (prefix_dominates _ _ _).trans
    (exposedAvg_bound _ hw (by rw [compl_compl]; exact h) (by omega))

end
end Paper.AllToAll
