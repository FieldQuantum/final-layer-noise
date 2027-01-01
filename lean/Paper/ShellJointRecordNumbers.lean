import Paper.ShellJointRecordDefs
import Mathlib.Data.Complex.ExponentialBounds

/-! SM S11. Count the first-passing radius, occupied side incidences and,
only for nonempty incidences, the occupied-cell count. The per-incidence
discount is the square root of the reserve from the second moment. -/
set_option autoImplicit false
namespace Paper.ShellJoint
open Real Finset Paper.DepthGeometry
noncomputable section

/-- Half of the log reserve of 0.05 per unit side length. -/
def incidenceDiscount (ℓ : ℝ) := exp (-ℓ/40)

theorem incidenceDiscount_pos (ℓ : ℝ) : 0 < incidenceDiscount ℓ := exp_pos _

private theorem base_incidence : 18 * (140*1321:ℝ) < exp 33 := by
  have h := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ exp 1 by
    linarith only [Real.exp_one_gt_d9]) 33
  rw [← exp_nat_mul, mul_one] at h
  exact lt_of_lt_of_le (by norm_num) h

private theorem base_cube : 5 * (140*1321:ℝ)^3 < exp 50 := by
  have h := pow_le_pow_left₀ (by norm_num) (show (27/10:ℝ) ≤ exp 1 by
    linarith only [Real.exp_one_gt_d9]) 50
  rw [← exp_nat_mul, mul_one] at h
  exact lt_of_lt_of_le (by norm_num) h

theorem discount_small {x K ℓ : ℝ} (hx : 1 ≤ x) (hK : K ≤ 140*1321*x)
    (hℓ : 1320*x ≤ ℓ) : 18*K*incidenceDiscount ℓ < 1 := by
  have hxe : x ≤ exp (x-1) := by linarith only [add_one_le_exp (x-1)]
  have h : 18*K < exp (ℓ/40) := by
    calc
      _ ≤ (18*(140*1321))*x := by linarith only [hK]
      _ ≤ (18*(140*1321))*exp (x-1) :=
        mul_le_mul_of_nonneg_left hxe (by norm_num)
      _ < exp 33 * exp (x-1) := mul_lt_mul_of_pos_right base_incidence (exp_pos _)
      _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith
  unfold incidenceDiscount
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  exact h

theorem record_cube {x K : ℝ} (hx : 1 ≤ x) (h₀ : 0 ≤ K) (hK : K ≤ 140*1321*x) :
    5*K^3 < exp (50*x) := by
  have hxe : x ≤ exp (x-1) := by linarith only [add_one_le_exp (x-1)]
  have h₁ := hK.trans (mul_le_mul_of_nonneg_left hxe (by norm_num))
  calc
    _ ≤ 5 * (140*1321 * exp (x-1))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 3) (by norm_num)
    _ = 5 * (140*1321)^3 * exp (x-1)^3 := by rw [mul_pow, mul_assoc]
    _ < exp 50 * exp (x-1)^3 := mul_lt_mul_of_pos_right base_cube (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      push_cast
      linarith

def multiplicity (K B : ℕ) : ℝ := if B = 0 then 1 else 4*(K:ℝ)^2

private theorem half_sum (n : ℕ) : (∑ i ∈ range n, (1/2:ℝ)^(i+1)) ≤ 1 := by
  simp_rw [pow_succ]
  rw [← Finset.sum_mul]
  linarith only [geom_sum_mul (1/2:ℝ) n, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

theorem incidence_sum {ι : Type*} {K : ℕ} (E : Finset ι) (hE : E.card ≤ 9*K)
    {r : ℝ} (hr : 0 ≤ r) (hs : 18*(K:ℝ)*r < 1) :
    (∑ I ∈ E.powerset, multiplicity K I.card * r^I.card) ≤ 1 + 4*(K:ℝ)^2 := by
  let f := fun b => multiplicity K b * r^b
  have hsmall : (E.card:ℝ)*r ≤ 1/2 := by
    have he : (E.card:ℝ) ≤ 9*K := by exact_mod_cast hE
    linarith only [hs, mul_le_mul_of_nonneg_right he hr]
  change (∑ I ∈ E.powerset, f I.card) ≤ _
  rw [sum_powerset, sum_range_succ', sum_powersetCard _ _ f, Nat.choose_zero_right, one_smul,
    show f 0 = 1 by simp [f,multiplicity], add_comm]
  apply add_le_add le_rfl
  have ht := mul_le_mul_of_nonneg_left (half_sum E.card)
    (by positivity : (0:ℝ) ≤ 4*(K:ℝ)^2)
  rw [mul_one, Finset.mul_sum] at ht
  refine le_trans (sum_le_sum ?_) ht
  intro b _
  rw [sum_powersetCard _ _ f, nsmul_eq_mul]
  have hc : (E.card.choose (b+1):ℝ) ≤ (E.card:ℝ)^(b+1) := by
    exact_mod_cast Nat.choose_le_pow E.card (b+1)
  have hf : f (b+1) = 4*(K:ℝ)^2 * r^(b+1) := by simp [f,multiplicity]
  rw [hf,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hc (pow_nonneg hr _)).trans
      (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsmall _)) (by positivity)

/-- The empty set of incidences has no stored population. -/
def counts (K : ℕ) (I : Finset Incidence) : Finset ℕ :=
  if I = ∅ then {0} else Icc 1 (4*K^2)

theorem counts_card (K : ℕ) (I : Finset Incidence) :
    ((counts K I).card : ℝ) = multiplicity K I.card := by
  by_cases h : I = ∅
  · simp [counts, h, multiplicity]
  · have hne : I.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    simp [counts, h, Nat.card_Icc, multiplicity, hne]

private theorem record_count {K j : ℕ} (R : Finset Record) (I : Finset Incidence)
    (hd : ∀ ξ ∈ R, ξ.j = j ∧ ξ.k ∈ counts K ξ.I) :
    ((R.filter (fun ξ => ξ.I = I)).card:ℝ) ≤ multiplicity K I.card := by
  rw [← counts_card]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Record.k
  · intro ξ hξ
    obtain ⟨hξ,he⟩ := mem_filter.mp hξ
    rw [← he]
    exact (hd ξ hξ).2
  · intro ξ hξ η hη he
    obtain ⟨hξ,hI⟩ := mem_filter.mp hξ
    obtain ⟨hη,hI'⟩ := mem_filter.mp hη
    have hj := (hd _ hξ).1.trans (hd _ hη).1.symm
    have hi := hI.trans hI'.symm
    cases ξ
    cases η
    simp only [Record.mk.injEq]
    exact ⟨hj,he,hi⟩

theorem one_radius {K j : ℕ} (R : Finset Record) (E : Finset Incidence)
    (hd : ∀ ξ ∈ R, ξ.j = j ∧ ξ.k ∈ counts K ξ.I ∧ ξ.I ⊆ E ∧ E.card ≤ 9*K)
    {r : ℝ} (hr : 0 ≤ r) (hs : 18*(K:ℝ)*r < 1) :
    (∑ ξ ∈ R, r^ξ.I.card) ≤ 1 + 4*(K:ℝ)^2 := by
  rcases R.eq_empty_or_nonempty with hR | ⟨η,hη⟩
  · rw [hR, sum_empty]
    positivity
  have hm (ξ) (hξ : ξ ∈ R) : ξ.I ∈ E.powerset := mem_powerset.mpr (hd _ hξ).2.2.1
  rw [← sum_fiberwise_of_maps_to (g := Record.I) hm]
  refine (sum_le_sum ?_).trans (incidence_sum E (hd _ hη).2.2.2 hr hs)
  intro I _
  rw [sum_congr rfl (show ∀ ξ ∈ R.filter (fun ξ => ξ.I = I), r^ξ.I.card = r^I.card
    from fun ξ hξ => by rw [(mem_filter.mp hξ).2]), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (record_count (K := K) (j := j) R I (fun ξ hξ => ⟨(hd _ hξ).1,(hd _ hξ).2.1⟩))
    (pow_nonneg hr _)

/-- The finite analogue of the sum over all positive incidence numbers.
Only radii that actually occur need an incidence cardinality estimate. -/
theorem weighted_records {K : ℕ} (R : Finset Record) (E : ℕ → Finset Incidence)
    (hd : ∀ ξ ∈ R, ξ.j < K ∧ ξ.k ∈ counts K ξ.I ∧
      ξ.I ⊆ E ξ.j ∧ (E ξ.j).card ≤ 9*K)
    {r : ℝ} (hr : 0 ≤ r) (hs : 18*(K:ℝ)*r < 1) :
    (∑ ξ ∈ R, r^ξ.I.card) ≤ 5*(K:ℝ)^3 := by
  have hm (ξ) (hξ : ξ ∈ R) : ξ.j ∈ range K := mem_range.mpr (hd _ hξ).1
  rw [← sum_fiberwise_of_maps_to (g := Record.j) hm]
  have hj (j : ℕ) : (∑ ξ ∈ R.filter (fun ξ => ξ.j = j), r^ξ.I.card) ≤ 1+4*(K:ℝ)^2 := by
    apply one_radius (j := j) _ (E j) _ hr hs
    intro ξ hξ
    obtain ⟨hξ,he⟩ := mem_filter.mp hξ
    exact ⟨he, by rw [← he]; exact (hd _ hξ).2⟩
  refine (sum_le_sum (fun j _ => hj j)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have h : (K:ℝ) ≤ (K:ℝ)^3 := by
    rcases K.eq_zero_or_pos with h | h
    · simp [h]
    · exact le_self_pow₀ (by exact_mod_cast (show 1 ≤ K from h)) (by decide)
  linarith only [h]

/-- The square root of the second moment envelope of a single record. -/
def recordWeight (x ℓ : ℝ) (h : ℕ) (ξ : Record) : ℝ :=
  exp (x/2*(2100 - 15*(h:ℝ))) * (incidenceDiscount ℓ)^ξ.I.card

theorem recordWeight_nonneg (x ℓ : ℝ) (h : ℕ) (ξ : Record) :
    0 ≤ recordWeight x ℓ h ξ :=
  mul_nonneg (exp_pos _).le (pow_nonneg (incidenceDiscount_pos _).le _)

theorem recordWeight_sq (x ℓ : ℝ) (h : ℕ) (ξ : Record) :
    recordWeight x ℓ h ξ ^ 2 =
    exp (x*(2100 - 15*(h:ℝ)) - 5/100 * (ξ.I.card:ℝ) * ℓ) := by
  unfold recordWeight incidenceDiscount
  rw [← exp_nat_mul, ← exp_add, sq, ← exp_add]
  congr 1
  ring

theorem recordWeight_sum {K : ℕ} {x ℓ : ℝ} (h : ℕ)
    (hx : 1 ≤ x) (hK : (K:ℝ) ≤ 140*1321*x) (hℓ : 1320*x ≤ ℓ)
    (R : Finset Record) (E : ℕ → Finset Incidence)
    (hd : ∀ ξ ∈ R, ξ.j < K ∧ ξ.k ∈ counts K ξ.I ∧
      ξ.I ⊆ E ξ.j ∧ (E ξ.j).card ≤ 9*K) :
    (∑ ξ ∈ R, recordWeight x ℓ h ξ) ≤ exp (x/2*(2200 - 15*(h:ℝ))) := by
  have hs := weighted_records R E hd (incidenceDiscount_pos ℓ).le (discount_small hx hK hℓ)
  unfold recordWeight
  rw [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (hs.trans (record_cube hx (by positivity) hK).le) (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end
end Paper.ShellJoint
