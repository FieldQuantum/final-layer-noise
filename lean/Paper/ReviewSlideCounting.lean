import Paper.ReviewSlideFamily

/-!
# Exact disagreement counts and the binomial bound for each energy level
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

variable {V roots : Labels} {E : Finset Edge}

def level (V : Labels) (E : Finset Edge) (j : ℕ) :=
  V.powerset.filter fun S => (badEdges E S).card = j

theorem level_count (h : strictSpans V E roots) (j : ℕ) :
    (level V E j).card ≤ 2^roots.card * E.card.choose j := by
  let encode := fun S => (badEdges E S, S ∩ roots)
  have hs : (level V E j).image encode ⊆ powersetCard j E ×ˢ roots.powerset := by
    intro p hp
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _, (mem_filter.mp hS).2⟩,
      mem_powerset.mpr inter_subset_right⟩
  have hi : Set.InjOn encode ↑(level V E j) :=
    (strict_discord_injective h).mono (filter_subset _ _)
  simpa only [card_image_of_injOn hi,card_product,card_powerset,card_powersetCard,mul_comm]
    using card_le_card hs

theorem level_sum (V : Labels) (E : Finset Edge) (t : ℝ) :
    ∑ S ∈ V.powerset, exp (-t*(badEdges E S).card) =
      ∑ j ∈ range (E.card+1), exp (-t)^j * (level V E j).card := by
  have h : ∀ S ∈ V.powerset, (badEdges E S).card ∈ range (E.card+1) :=
    fun S _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ _ ∈ level V E j, exp (-t)^j := by
      apply sum_congr rfl
      intro S hs
      rw [(mem_filter.mp hs).2,mul_comm,exp_nat_mul]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem binomial (h : strictSpans V E roots) (t : ℝ) :
    (∑ S ∈ V.powerset, exp (-t*(badEdges E S).card)) ≤
      (2:ℝ)^roots.card * (1+exp (-t))^E.card := by
  rw [level_sum,add_comm (1:ℝ),add_pow,mul_sum]
  apply sum_le_sum
  intro j _
  rw [one_pow,mul_one,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast level_count h j

theorem t_choice {d : ℕ} (hd : 1 ≤ d) :
    exp (-(forwardT d)) = ((d:ℝ)^12)⁻¹ := by
  have hp : 0 < (d:ℝ) := by positivity
  unfold forwardT
  rw [exp_neg,show (12:ℝ) = (↑(12:ℕ):ℝ) by norm_num, exp_nat_mul,exp_log hp]

theorem partition {d b n : ℕ} (h : strictSpans V E roots) (hd : 1 ≤ d)
    (hr : roots.card ≤ 1 + 192*b*d) (he : E.card ≤ 2*n) :
    (∑ S ∈ V.powerset, exp (-(forwardT d)*(badEdges E S).card)) ≤
      (2:ℝ)^(1 + 192*b*d) * (1+((d:ℝ)^12)⁻¹)^(2*n) := by
  have hb := binomial h (forwardT d)
  rw [t_choice hd] at hb
  exact hb.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hr)
    (pow_le_pow_right₀ (by exact le_add_of_nonneg_right (by positivity)) he)
    (by positivity) (by positivity))

end
end Paper.ReviewSlide
