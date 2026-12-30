import Paper.ContourSplitFlip

/-!
# Purity and the product over possible surviving contours

One reference bit determines the residual labels on a connected slice.
A nonnegative sum over all pairs of residual labels and survivor sets
therefore dominates any choices of the decomposition and erasure. Purity
pays for the sites flipped in each such sum.
-/

set_option autoImplicit false

namespace Paper.ContourSplit

open Finset
open FinalLayer (Point side island ConstantOnEdges)
open DepthGeometry (gridEdges mem_gridEdges inc disagreements Aligned)

noncomputable section

variable {W S T : Finset Point} {θ θ' : ℝ} {m : Fin 4}
  {a : Finset Point → ℝ} {K : Finset (Finset Edge)}

theorem reference_unique (hw : island side W) (hs : S ⊆ W) (ht : T ⊆ W)
    (he : walls W S = walls W T) {r : Point} (hr : r ∈ W) (hb : r ∈ S ↔ r ∈ T) :
    S = T := by
  have hedge : ∀ x y, (x,y) ∈ gridEdges W →
      ((x ∈ S ↔ x ∈ T) ↔ (y ∈ S ↔ y ∈ T)) := by
    intro x y h
    have h' : dual (x,y) ∈ walls W S ↔ dual (x,y) ∈ walls W T := by rw [he]
    simp only [mem_dual_walls h] at h'
    tauto
  have hc : ConstantOnEdges side W (fun z => z ∈ S ↔ z ∈ T) := by
    intro x hx y hy h
    have hxy : x = y ∨ (∃ b, y = inc b x) ∨ (∃ b, x = inc b y) := by
      simp only [side,FinalLayer.touch] at h
      simp only [Bool.exists_bool,inc,FinalLayer.atLine,FinalLayer.coord,Prod.ext_iff,
        Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      omega
    rcases hxy with rfl|hxy|hyx
    · rfl
    · exact hedge _ _ (mem_gridEdges.mpr ⟨hx,hy,hxy⟩)
    · exact (hedge _ _ (mem_gridEdges.mpr ⟨hy,hx,hyx⟩)).symm
  ext p
  by_cases hp : p ∈ W
  · exact (hw.2 _ hp _ hr _ hc).mpr hb
  · exact iff_of_false (fun h => hp (hs h)) (fun h => hp (ht h))

/-- All labels agreeing with a given union of retained edges. -/
def residual (W : Finset Point) (K : Finset (Finset Edge)) :=
  W.powerset.filter fun Y => walls W Y = K.biUnion id

theorem card_residual (hw : island side W) (K : Finset (Finset Edge)) :
    (residual W K).card ≤ 2 := by
  obtain ⟨r,hr⟩ := hw.1
  let bit := fun Y : Finset Point => decide (r ∈ Y)
  have hinj : Set.InjOn bit (residual W K : Set (Finset Point)) := by
    intro A ha B hb he
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact reference_unique hw (mem_powerset.mp ha) (mem_powerset.mp hb)
      (ha'.trans hb'.symm) hr (by simpa [bit] using he)
  simpa using card_le_card_of_injOn bit (fun _ _ => mem_univ _) hinj

theorem deleted_cost {n d : ℕ} (hθ' : θ ≤ θ')
    (h : (d : ℝ) * Real.log 2 ≤ θ * n) :
    Real.exp (-θ' * n) ≤ (1 / 2 : ℝ) ^ d := by
  calc
    _ ≤ Real.exp (-((d : ℝ) * Real.log 2)) := by
      rw [neg_mul,Real.exp_le_exp,neg_le_neg_iff]
      exact h.trans (mul_le_mul_of_nonneg_right hθ' (Nat.cast_nonneg _))
    _ = _ := by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div,inv_pow]

private def factor (t : ℝ) (F : Finset (Finset Edge)) :=
  ∏ C ∈ F, Real.exp (-t * C.card)

private theorem factor_nonneg (t : ℝ) (F : Finset (Finset Edge)) : 0 ≤ factor t F :=
  prod_nonneg fun _ _ => (Real.exp_pos _).le

private def score (a : Finset Point → ℝ) (S Y : Finset Point) :=
  a S * (1 / 2 : ℝ) ^ (flipSet S Y).card

private theorem score_nonneg (ha : 0 ≤ a S) (Y : Finset Point) : 0 ≤ score a S Y :=
  mul_nonneg ha (by positivity)

private theorem pointwise (hs : S ⊆ W) (ha : 0 ≤ a S) (hal : 0 < a S → Aligned W S m)
    (hθ' : θ ≤ θ') :
    a S * Real.exp (-θ' * disagreements W S) ≤
      ∑ F ∈ (catalogue W m θ).powerset, factor θ' F * ∑ Y ∈ residual W F, score a S Y := by
  have hnn (F : Finset (Finset Edge)) (_ : F ∈ (catalogue W m θ).powerset) :
      0 ≤ factor θ' F * ∑ Y ∈ residual W F, score a S Y :=
    mul_nonneg (factor_nonneg _ _) (sum_nonneg fun _ _ => score_nonneg ha _)
  rcases ha.eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
    exact sum_nonneg hnn
  obtain ⟨F,hf,Y,hy,n,hy',hlen,hcost⟩ := erase_disagreements hs (hal hp) θ
  have hyr : Y ∈ residual W F := mem_filter.mpr ⟨hy,hy'⟩
  have hf' : factor θ' F = Real.exp (-θ' * (∑ C ∈ F, C.card : ℕ)) := by
    rw [factor,← Real.exp_sum,Nat.cast_sum,mul_sum]
  refine le_trans ?_ (single_le_sum hnn hf)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (fun Y (_ : Y ∈ residual W F) => score_nonneg ha Y) hyr)
    (factor_nonneg _ _))
  rw [← hlen,Nat.cast_add,mul_add,Real.exp_add,hf',score]
  rw [← mul_assoc,mul_comm (a S * _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (deleted_cost hθ' hcost) ha)
    (Real.exp_pos _).le

private theorem sum_residual (hw : island side W)
    (hp : ∀ Y ∈ W.powerset, (∑ S ∈ W.powerset, score a S Y) ≤ 1)
    (F : Finset (Finset Edge)) :
    (∑ S ∈ W.powerset, ∑ Y ∈ residual W F, score a S Y) ≤ 2 := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _Y ∈ residual W F, (1 : ℝ) :=
      sum_le_sum fun Y hy => hp Y (mem_filter.mp hy).1
    _ = ((residual W F).card : ℝ) := by simp
    _ ≤ 2 := by exact_mod_cast card_residual hw F

/-- The residual label field on a connected slice contributes at most two.
Every term in the expanded product is nonnegative, so the product can also
include subsets of contours which cannot occur together. -/
theorem pressure_product (hw : island side W) (_hθ : 0 ≤ θ) (hθ' : θ ≤ θ')
    (ha : ∀ S ∈ W.powerset, 0 ≤ a S)
    (hal : ∀ S ∈ W.powerset, 0 < a S → Aligned W S m)
    (hp : ∀ Y ∈ W.powerset,
      (∑ S ∈ W.powerset, a S * (1 / 2 : ℝ) ^ ((S \ Y) ∪ (Y \ S)).card) ≤ 1) :
    (∑ S ∈ W.powerset, a S * Real.exp (-θ' * disagreements W S)) ≤
      2 * ∏ C ∈ catalogue W m θ, (1 + Real.exp (-θ' * C.card)) := by
  refine (sum_le_sum fun S hs =>
    pointwise (mem_powerset.mp hs) (ha S hs) (hal S hs) hθ').trans ?_
  rw [sum_comm,prod_one_add,mul_sum]
  apply sum_le_sum
  intro F _
  rw [← mul_sum,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_residual hw hp F) (factor_nonneg _ _)

/-- The additive pressure cost consists of one reference bit plus the sum
of the surviving contour weights. -/
theorem pressure_exp (hw : island side W) (hθ : 0 ≤ θ) (hθ' : θ ≤ θ')
    (ha : ∀ S ∈ W.powerset, 0 ≤ a S)
    (hal : ∀ S ∈ W.powerset, 0 < a S → Aligned W S m)
    (hp : ∀ Y ∈ W.powerset,
      (∑ S ∈ W.powerset, a S * (1 / 2 : ℝ) ^ ((S \ Y) ∪ (Y \ S)).card) ≤ 1) :
    (∑ S ∈ W.powerset, a S * Real.exp (-θ' * disagreements W S)) ≤
      Real.exp (Real.log 2 + ∑ C ∈ catalogue W m θ, Real.exp (-θ' * C.card)) := by
  apply (pressure_product hw hθ hθ' ha hal hp).trans
  rw [Real.exp_add,Real.exp_log (by norm_num),Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply prod_le_prod (fun _ _ => by positivity)
  intro C _
  rw [add_comm]
  exact Real.add_one_le_exp _

end

end Paper.ContourSplit
