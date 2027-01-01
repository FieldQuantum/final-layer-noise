import Paper.AllToAllExposure

/-! # Conditional first moments given the exposed part of a matching

After j reveals, B is reduced by the number of crossings seen so far,
and the total register size by exactly twice j. Thus the conditional
expectation of the next multiplier depends on the history only through
these two counts. We prove the finite tower identity of S8 directly. -/
set_option autoImplicit false

namespace Paper.AllToAll
open Finset
noncomputable section

theorem reveal_count (k : ℕ) : ⌈(k:ℝ) / 2⌉₊ = (k+1)/2 := by
  by_cases hk : k = 0
  · simp [hk]
  rw [Nat.ceil_eq_iff (by omega),lt_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num)]
  constructor
  · exact_mod_cast (show ((k+1)/2-1) * 2 < k by omega)
  exact_mod_cast (show k ≤ (k+1)/2 * 2 by omega)

variable {V : Type} [LinearOrder V] [Fintype V] {W H : Finset V} {x y : V}

omit [Fintype V] in
theorem crossingBit_edge (hx : x ∈ H) (y : V) :
    crossingBit H (edge x y) = if y ∈ H then 0 else 1 := by
  rcases le_total x y with h|h
  · simp [edge,crossingBit,min_eq_left h,max_eq_right h,hx]
  simp [edge,crossingBit,min_eq_right h,max_eq_left h,hx]

theorem reveal_counts (hx : x ∈ W ∩ H) (hy : y ∈ W.erase x) :
    (rest W x y ∩ H).card + 2 = (W ∩ H).card + crossingBit H (edge x y) ∧
    (rest W x y ∩ Hᶜ).card + crossingBit H (edge x y) = (W ∩ Hᶜ).card := by
  have hh := (mem_inter.mp hx).2
  have hX : x ∉ W ∩ Hᶜ := by simp [hh]
  have hY := (mem_erase.mp hy).2
  have h₁ := card_erase_add_one hx
  rw [crossingBit_edge hh,rest,erase_inter,erase_inter,erase_inter,erase_inter,
    erase_eq_of_not_mem hX]
  by_cases hin : y ∈ H
  · have h₂ : y ∈ (W ∩ H).erase x :=
      mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_inter.mpr ⟨hY,hin⟩⟩
    have h₃ : y ∉ W ∩ Hᶜ := by simp [hin]
    rw [if_pos hin,erase_eq_of_not_mem h₃]
    have h₄ := card_erase_add_one h₂
    omega
  have h₂ : y ∉ (W ∩ H).erase x := by simp [hin]
  have h₃ : y ∈ W ∩ Hᶜ := mem_inter.mpr ⟨hY,mem_compl.mpr hin⟩
  rw [if_neg hin,erase_eq_of_not_mem h₂]
  have h₄ := card_erase_add_one h₃
  omega

/-- Conditional multiplier at the next exposure as a function of the
already exposed crossing count. -/
def nextFactor (j : ℕ) (W H : Finset V) (M : Finset (V × V)) : ℝ :=
  1 - ((W ∩ Hᶜ).card - (prefixCount j W H M : ℝ)) / (W.card - 2*(j:ℝ) - 1) / 5

theorem nextFactor_zero (hw : Even W.card) (hx : x ∈ W ∩ H)
    (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card) (M : Finset (V × V)) :
    nextFactor 0 W H M = pairingAvg W (partnerTest W x (fun y => edgeFactor H (edge x y))) := by
  rw [(crossing_conditional hw hx hle).2.1,crossing_probability hw hx]
  have hc : (W ∩ H).card + (W ∩ Hᶜ).card = W.card := by
    rw [show W ∩ Hᶜ = W \ H by ext; simp,card_inter_add_card_sdiff]
  simp only [nextFactor,prefixCount,Nat.cast_zero,sub_zero,mul_zero,← Nat.cast_add,hc]

theorem nextFactor_step (j : ℕ) (h : (W ∩ H).Nonempty)
    (hx : x = (W ∩ H).min' h) (hy : y ∈ W.erase x)
    {M : Finset (V × V)} (he : edge x y ∈ M) (hp : Perfect W M) :
    nextFactor (j+1) W H M = nextFactor j (rest W x y) H (M.erase (edge x y)) := by
  have hm : x ∈ W ∩ H := hx.symm ▸ min'_mem _ h
  have hc := (reveal_counts hm hy).2
  have hs : (rest W x y).card + 2 = W.card := by
    rw [card_rest (mem_inter.mp hm).1 hy]
    have h₀ := card_pos.mpr ⟨_,hy⟩
    rw [card_erase_of_mem (mem_inter.mp hm).1] at h₀
    omega
  rw [nextFactor,nextFactor,prefixCount_step j h hx hy he hp,← hc,← hs]
  push_cast
  ring

theorem nextFactor_le (j : ℕ) (hw : Even W.card)
    (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card) (hj : 2*(j+1) ≤ (W ∩ H).card + 1)
    {M : Finset (V × V)} (hp : Perfect W M) : nextFactor j W H M ≤ 9/10 := by
  induction j generalizing W M with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (W ∩ H).card by omega)
    rw [nextFactor_zero hw hx hle]
    exact (crossing_conditional hw hx hle).2.2
  | succ j ih =>
    have h : (W ∩ H).Nonempty := card_pos.mp (by omega)
    let x := (W ∩ H).min' h
    have hx : x ∈ W ∩ H := min'_mem _ h
    obtain ⟨y,hy,he⟩ := hp.partner (mem_inter.mp hx).1
    obtain ⟨hs,hc⟩ := smaller_preserved (y := y) hx hle
    have hp' := hp.remove he
    rw [rest_edge] at hp'
    rw [nextFactor_step j h (x := x) rfl hy he hp]
    exact ih (even_rest hw (mem_inter.mp hx).1 hy) hs (by omega) hp'

/-- Tower equality for the exact next crossing multiplier at every depth
of the guaranteed exposure window. -/
theorem conditional_tower (j : ℕ) (hw : Even W.card)
    (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card) (hj : 2*(j+1) ≤ (W ∩ H).card + 1) :
    exposedAvg (j+1) W H =
      pairingAvg W (fun M => (4/5 : ℝ)^prefixCount j W H M * nextFactor j W H M) := by
  induction j generalizing W with
  | zero =>
    have h : (W ∩ H).Nonempty := card_pos.mp (by omega)
    let x := (W ∩ H).min' h
    have hx : x ∈ W ∩ H := min'_mem _ h
    simp only [prefixCount,pow_zero,one_mul,nextFactor_zero hw hx hle,pairingAvg_const hw]
    rw [exposedAvg_step 0 hw h,partner_uniform hw (mem_inter.mp hx).1]
    congr 1
    apply sum_congr rfl
    intro y hy
    rw [exposedAvg_zero (even_rest hw (mem_inter.mp hx).1 hy),mul_one]
  | succ j ih =>
    have h : (W ∩ H).Nonempty := card_pos.mp (by omega)
    let x := (W ∩ H).min' h
    have hx : x ∈ W ∩ H := min'_mem _ h
    rw [exposedAvg_step _ hw h,pairingAvg_reveal hw (mem_inter.mp hx).1]
    congr 1
    apply sum_congr rfl
    intro y hy
    obtain ⟨hs,hc⟩ := smaller_preserved (y := y) hx hle
    rw [ih (even_rest hw (mem_inter.mp hx).1 hy) hs (by omega),← pairingAvg_mul]
    unfold pairingAvg
    congr 1
    apply sum_congr rfl
    intro M hM
    have hp := mem_pairings.mp hM
    have hp' := hp.insert (mem_inter.mp hx).1 hy
    dsimp only
    rw [nextFactor_step j h (x := x) rfl hy (mem_insert_self _ _) hp',
      prefixCount_step j h (x := x) rfl hy (mem_insert_self _ _) hp',
      erase_insert hp.no_new_edge,pow_add,mul_assoc]
    congr 1
    unfold crossingBit edgeFactor
    split <;> norm_num

end
end Paper.AllToAll
