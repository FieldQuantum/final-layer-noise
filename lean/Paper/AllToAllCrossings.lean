import Paper.AllToAllMatching

/-! S8 matching decay. The unnormalized sum exposes one partner at a time.
Every conditional average is evaluated using actual finite cardinalities. -/

set_option autoImplicit false
namespace Paper.AllToAll
open Finset
noncomputable section

variable {V : Type} [LinearOrder V]

def edgeFactor (H : Finset V) (e : V × V) : ℝ :=
  if e.1 ∈ H ↔ e.2 ∈ H then 1 else 4/5

def multiplier (H : Finset V) (M : Finset (V × V)) : ℝ :=
  ∏ e ∈ M, edgeFactor H e

def crossings (H : Finset V) (M : Finset (V × V)) : ℕ :=
  (M.filter (fun e => ¬ (e.1 ∈ H ↔ e.2 ∈ H))).card

theorem multiplier_eq (H : Finset V) (M : Finset (V × V)) :
    multiplier H M = (4/5 : ℝ) ^ crossings H M := by
  have h (e : V × V) : edgeFactor H e =
      if ¬ (e.1 ∈ H ↔ e.2 ∈ H) then 4/5 else 1 := by
    unfold edgeFactor
    split_ifs <;> rfl
  simp only [multiplier,h,crossings,prod_ite,prod_const,one_pow,mul_one]

theorem multiplier_le_one (H : Finset V) (M : Finset (V × V)) :
    multiplier H M ≤ 1 := by
  rw [multiplier_eq]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem edgeFactor_nonneg (H : Finset V) (e : V × V) : 0 ≤ edgeFactor H e := by
  unfold edgeFactor
  split <;> norm_num

variable [Fintype V]

/-- Number of vertices on the smaller side of the cut in the remaining register. -/
def smaller (W H : Finset V) : ℕ := min (W ∩ H).card (W ∩ Hᶜ).card

theorem edgeFactor_compl (H : Finset V) (e : V × V) :
    edgeFactor Hᶜ e = edgeFactor H e := by
  simp only [edgeFactor,mem_compl,not_iff_not]

theorem smaller_rest (W H : Finset V) (x y : V) :
    smaller W H - 2 ≤ smaller (rest W x y) H := by
  have h (A : Finset V) : (W ∩ A).card - 2 ≤ (rest W x y ∩ A).card := by
    rw [rest, erase_inter, erase_inter]
    have h₁ : (W ∩ A).card - 1 ≤ ((W ∩ A).erase x).card := pred_card_le_card_erase
    have h₂ : ((W ∩ A).erase x).card - 1 ≤ (((W ∩ A).erase x).erase y).card :=
      pred_card_le_card_erase
    omega
  unfold smaller
  have := h H
  have := h Hᶜ
  omega

variable {W H : Finset V} {x : V}

/-- At a site on the smaller side at least half of the possible partners
are on the opposite side. -/
theorem vertex_bound (hx : x ∈ W ∩ H) (hsmall : (W ∩ H).card ≤ (W ∩ Hᶜ).card) :
    (∑ y ∈ W.erase x, edgeFactor H (edge x y)) ≤ ((W.erase x).card : ℝ) * (9/10) := by
  obtain ⟨hx,hxH⟩ := mem_inter.mp hx
  have he (y : V) : edgeFactor H (edge x y) = 1 - (if y ∈ Hᶜ then 1/5 else 0) := by
    rcases le_total x y with h|h
    · by_cases hy : y ∈ H <;>
        norm_num [edgeFactor,edge,min_eq_left h,max_eq_right h,hxH,hy]
    · by_cases hy : y ∈ H <;>
        norm_num [edgeFactor,edge,min_eq_right h,max_eq_left h,hxH,hy]
  have hi : W.erase x ∩ Hᶜ = W ∩ Hᶜ := by
    rw [erase_inter, erase_eq_of_not_mem (by simp [hxH])]
  have hw : (W ∩ H).card + (W ∩ Hᶜ).card = W.card := by
    rw [show W ∩ Hᶜ = W \ H by ext; simp, card_inter_add_card_sdiff]
  have hc : (W.erase x).card ≤ 2 * (W ∩ Hᶜ).card := by
    have h := card_erase_add_one hx
    omega
  have hc' : ((W.erase x).card : ℝ) ≤ 2 * ((W ∩ Hᶜ).card : ℝ) := by exact_mod_cast hc
  simp only [he,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,hi,sum_const,nsmul_eq_mul]
  linarith

theorem choose_vertex (h : 0 < smaller W H) :
    ∃ x ∈ W, (∑ y ∈ W.erase x, edgeFactor H (edge x y)) ≤ ((W.erase x).card : ℝ) * (9/10) := by
  obtain ⟨hl,hr⟩ := lt_min_iff.mp h
  rcases le_total (W ∩ H).card (W ∩ Hᶜ).card with hs|hs
  · obtain ⟨x,hx⟩ := card_pos.mp hl
    exact ⟨x, (mem_inter.mp hx).1, vertex_bound hx hs⟩
  · obtain ⟨x,hx⟩ := card_pos.mp hr
    refine ⟨x, (mem_inter.mp hx).1, ?_⟩
    simpa only [edgeFactor_compl] using vertex_bound hx (by simpa only [compl_compl])


/-- Expose at most two vertices per reveal. This recursion applies to *any*
remaining register and thus also to each possible history of previous reveals. -/
theorem multiplier_sum_le {m : ℕ} (hw : W.card = 2*m) (r : ℕ)
    (hr : 2*r ≤ smaller W H + 1) :
    (∑ M ∈ pairings W, multiplier H M) ≤ (pairingCount m : ℝ) * (9/10)^r := by
  induction r generalizing m W with
  | zero =>
    calc
      _ ≤ ∑ _M ∈ pairings W, (1:ℝ) := sum_le_sum fun M _ => multiplier_le_one _ _
      _ = _ := by simp [card_pairings hw]
  | succ r ih =>
    obtain ⟨x,hx,hx'⟩ := choose_vertex (W := W) (H := H) (by omega)
    cases m with
    | zero => have := card_pos.mpr ⟨x,hx⟩; omega
    | succ m =>
      let c := (pairingCount m : ℝ) * (9/10)^r
      have hc : 0 ≤ c := by unfold c; positivity
      have hy (y) (hy : y ∈ W.erase x) :
          (∑ M ∈ pairings (rest W x y), multiplier H (insert (edge x y) M)) ≤
            edgeFactor H (edge x y) * c := by
        have hp : (rest W x y).card = 2*m := by rw [card_rest hx hy]; omega
        have hr' : 2*r ≤ smaller (rest W x y) H + 1 := by
          have := smaller_rest W H x y
          omega
        apply le_trans _ (mul_le_mul_of_nonneg_left (ih hp hr') (edgeFactor_nonneg _ _))
        rw [mul_sum]
        apply le_of_eq
        exact sum_congr rfl fun M hM =>
          prod_insert ((mem_pairings.mp hM).no_new_edge)
      rw [reveal_partner hx]
      apply le_trans (sum_le_sum hy)
      rw [← sum_mul]
      apply le_trans (mul_le_mul_of_nonneg_right hx' hc)
      have hcard : (W.erase x).card = 2*m+1 := by rw [card_erase_of_mem hx, hw]; omega
      unfold c
      rw [hcard,pairingCount,pow_succ,Nat.cast_mul]
      exact le_of_eq (by ring)

/-- The number of guaranteed reveals is the ceiling of half the smaller cut. -/
theorem crossing_bound (hw : Even W.card) (H : Finset V) :
    (∑ M ∈ pairings W, multiplier H M) ≤
      ((pairings W).card : ℝ) * (9/10)^((smaller W H + 1)/2) := by
  obtain ⟨m,hm⟩ := hw
  have h : W.card = 2*m := by omega
  rw [card_pairings h]
  exact multiplier_sum_le h _ (by omega)

end
end Paper.AllToAll
