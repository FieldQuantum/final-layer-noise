import Paper.AllToAllLaw

/-! # Conditional probabilities during the matching exposure

An unmatched register W is allowed to be arbitrary. Splitting the
normalized sum over its perfect matchings gives a uniform partner and
a uniform law on the remainder for each choice of that partner. -/
set_option autoImplicit false
namespace Paper.AllToAll
open Finset
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {W : Finset V} {x : V}

def pairingAvg (W : Finset V) (f : Finset (V × V) → ℝ) : ℝ :=
  ((pairings W).card : ℝ)⁻¹ * ∑ M ∈ pairings W, f M

theorem pairingAvg_const (hw : Even W.card) (a : ℝ) :
    pairingAvg W (fun _ => a) = a := by
  have h : (0:ℝ) < (pairings W).card := by exact_mod_cast card_pos.mpr (pairings_nonempty hw)
  rw [pairingAvg,sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ h.ne']

theorem pairingAvg_mul (W : Finset V) (a : ℝ) (f : Finset (V × V) → ℝ) :
    pairingAvg W (fun M => a * f M) = a * pairingAvg W f := by
  rw [pairingAvg,← mul_sum,mul_left_comm,pairingAvg]

omit [Fintype V] in
theorem even_rest {y : V} (hw : Even W.card) (hx : x ∈ W) (hy : y ∈ W.erase x) :
    Even (rest W x y).card := by
  obtain ⟨m,hm⟩ := hw
  rw [card_rest hx hy]
  exact ⟨m-1,by omega⟩

/-- The normalized finite tower identity for arbitrary tests. -/
theorem pairingAvg_reveal (hw : Even W.card) (hx : x ∈ W) (f : Finset (V × V) → ℝ) :
    pairingAvg W f =
      ((W.erase x).card:ℝ)⁻¹ * ∑ y ∈ W.erase x,
        pairingAvg (rest W x y) (fun M => f (insert (edge x y) M)) := by
  obtain ⟨m,hm⟩ := hw
  have hw' : 0 < W.card := card_pos.mpr ⟨_,hx⟩
  cases m with
  | zero => omega
  | succ m =>
    have hcard : W.card = 2*(m+1) := by omega
    have herase : (W.erase x).card = 2*m+1 := by rw [card_erase_of_mem hx]; omega
    rw [pairingAvg,card_pairings hcard,pairingCount,reveal_partner hx,Nat.cast_mul,
      mul_inv,herase,mul_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro y hy
    rw [pairingAvg,card_pairings (show (rest W x y).card = 2*m by rw [card_rest hx hy]; omega)]

/-- Test a function on the unique partner. The sum form avoids arbitrary
choices on inputs that are not perfect matchings. -/
def partnerTest (W : Finset V) (x : V) (g : V → ℝ) (M : Finset (V × V)) : ℝ :=
  ∑ y ∈ W.erase x, if edge x y ∈ M then g y else 0

omit [Fintype V] in
theorem partner_unique {M : Finset (V × V)} {y z : V}
    (hp : Perfect W M) (hy : edge x y ∈ M) (hz : edge x z ∈ M) : y = z :=
  edge_injective x (hp.unique x _ _ hy hz ((touches_edge _ _ _).mpr (Or.inl rfl))
    ((touches_edge _ _ _).mpr (Or.inl rfl)))

omit [Fintype V] in
theorem partnerTest_eq {M : Finset (V × V)} {y : V} (hp : Perfect W M)
    (hy : y ∈ W.erase x) (he : edge x y ∈ M) (g : V → ℝ) :
    partnerTest W x g M = g y := by
  rw [partnerTest,sum_eq_single_of_mem _ hy]
  · exact if_pos he
  intro z _ hz
  exact if_neg fun h => hz (partner_unique hp h he)

theorem partner_uniform (hw : Even W.card) (hx : x ∈ W) (g : V → ℝ) :
    pairingAvg W (partnerTest W x g) =
      ((W.erase x).card:ℝ)⁻¹ * ∑ y ∈ W.erase x, g y := by
  rw [pairingAvg_reveal hw hx]
  congr 1
  apply sum_congr rfl
  intro y hy
  refine Eq.trans ?_ (pairingAvg_const (even_rest hw hx hy) (g y))
  unfold pairingAvg
  congr 1
  exact sum_congr rfl fun M hM =>
    partnerTest_eq ((mem_pairings.mp hM).insert hx hy) hy (mem_insert_self _ _) g

variable {H : Finset V}

/-- Exact probability B/(A+B−1) that the next partner is outside H. -/
theorem crossing_probability (hw : Even W.card) (hx : x ∈ W ∩ H) :
    pairingAvg W (partnerTest W x (fun y => if y ∈ Hᶜ then 1 else 0)) =
      ((W ∩ Hᶜ).card:ℝ) / ((W ∩ H).card + ((W ∩ Hᶜ).card:ℝ) - 1) := by
  obtain ⟨hx,hH⟩ := mem_inter.mp hx
  have he : W.erase x ∩ Hᶜ = W ∩ Hᶜ := by
    rw [erase_inter,erase_eq_of_not_mem (by simp [hH])]
  have hc : (W ∩ H).card + (W ∩ Hᶜ).card = W.card := by
    rw [show W ∩ Hᶜ = W \ H by ext; simp,card_inter_add_card_sdiff]
  rw [partner_uniform hw hx,← sum_filter,filter_mem_eq_inter,he,sum_const,nsmul_eq_mul,
    mul_one,← Nat.cast_add,hc,card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr ⟨_,hx⟩),
    Nat.cast_one,div_eq_mul_inv,mul_comm]

/-- The smaller side condition ensures probability at least one half.
The normalized crossing multiplier has conditional mean at most 9/10. -/
theorem crossing_conditional (hw : Even W.card) (hx : x ∈ W ∩ H)
    (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card) :
    let p := pairingAvg W (partnerTest W x (fun y => if y ∈ Hᶜ then 1 else 0))
    let m := pairingAvg W (partnerTest W x (fun y => edgeFactor H (edge x y)))
    1/2 ≤ p ∧ m = 1 - p/5 ∧ m ≤ 9/10 := by
  intro p m
  have hA : (1:ℝ) ≤ (W ∩ H).card := by exact_mod_cast (card_pos.mpr ⟨_,hx⟩)
  have hB : ((W ∩ H).card:ℝ) ≤ (W ∩ Hᶜ).card := by exact_mod_cast hle
  have hp : 1/2 ≤ p := by
    rw [show p = _ from crossing_probability hw hx,le_div_iff₀ (by linarith)]
    linarith
  have he (y : V) : edgeFactor H (edge x y) =
      1 - (if y ∈ Hᶜ then 1 else 0) / 5 := by
    have hH := (mem_inter.mp hx).2
    rcases le_total x y with h|h
    · by_cases hy : y ∈ H <;>
        norm_num [edgeFactor,edge,min_eq_left h,max_eq_right h,hH,hy]
    · by_cases hy : y ∈ H <;>
        norm_num [edgeFactor,edge,min_eq_right h,max_eq_left h,hH,hy]
  have hm : m = 1 - p/5 := by
    have hc : (0:ℝ) < (W.erase x).card := by
      rw [card_erase_of_mem (mem_inter.mp hx).1]
      obtain ⟨k,hk⟩ := hw
      have h := card_pos.mpr ⟨x,(mem_inter.mp hx).1⟩
      exact_mod_cast (show 0 < W.card - 1 by omega)
    unfold m p
    rw [partner_uniform hw (mem_inter.mp hx).1,partner_uniform hw (mem_inter.mp hx).1]
    simp_rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv,← sum_mul]
    rw [mul_sub,inv_mul_cancel₀ hc.ne']
    ring
  exact ⟨hp,hm,by linarith⟩

end
end Paper.AllToAll
