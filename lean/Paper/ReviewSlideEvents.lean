import Paper.ReviewSlideCoins
import Paper.ReviewSlideRate

/-!
# Exact endpoint probabilities and midpoint decomposition of the constrained mass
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

namespace Coins

/-- No sites join during a backward passage. -/
theorem backward (es : List Edge) (S : Labels) (f : TestFn) :
    evalList es f S = ((paths [] es S).map fun b =>
      b.w * (4/5:ℝ)^changes es b * f b.cur).sum := by
  simpa only [grow,List.length_nil,pow_zero,one_mul] using evaluate [] es S f

theorem backward_weight (es : List Edge) (S : Labels) (f : TestFn) :
    evalList es f S = ((paths [] es S).map fun b =>
      (2/5:ℝ)^changes es b * f b.cur).sum := by
  simpa only [List.length_nil,pow_zero,one_mul,← backward] using
    (event [] es S (fun b => f b.cur)).symm

theorem endpoint {V U : Labels} (hu : U ⊆ V) (es : List Edge)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V) (T : Labels) (ht : T ⊆ V) :
    flowList V es (seedPts V U) T = (2/3:ℝ)^U.card *
      ∑ S ∈ U.powerset, ((paths [] es S).map fun b =>
        (2/5:ℝ)^changes es b * (if b.cur = T then 1 else 0)).sum := by
  let f : TestFn := fun R => if R = T then 1 else 0
  have h := flowList_adjoint es he (seedPts V U) f
  simp only [f,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_powerset,ht,↓reduceIte] at h
  rw [h,mul_sum,← sum_subset (powerset_mono.mpr hu)]
  · apply sum_congr rfl
    intro S hS
    rw [seedPts,if_pos (mem_powerset.mp hS),inter_eq_left.mpr hu,backward_weight]
  intro S _ hn
  rw [seedPts,if_neg (fun h => hn (mem_powerset.mpr h)),zero_mul]

theorem restricted {V : Labels} (es : List Edge)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V) (a : Labels → ℝ)
    (accept : Labels → Prop) [DecidablePred accept] :
    ∑ T ∈ V.powerset.filter accept, flowList V es a T =
      ∑ S ∈ V.powerset, a S * ((paths [] es S).map fun b =>
        b.w * (4/5:ℝ)^changes es b * (if accept b.cur then 1 else 0)).sum := by
  rw [sum_filter]
  have h := flowList_adjoint es he a (fun R => if accept R then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [h]
  exact sum_congr rfl fun S _ => congrArg (a S * ·) (backward es S _)

end Coins

variable {L d K : ℕ}

theorem gates_inside (V P : Finset (Site L)) (d a n : ℕ) :
    ∀ e ∈ forwardLayersPts V P d a n, e.1 ∈ V.image siteToPoint ∧
      e.2 ∈ V.image siteToPoint ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp he
  obtain ⟨h₁,h₂,h₃⟩ := layerEdgesPts_in_growRegion (s := a+j+1) le_rfl hj
  have hs := image_subset_image (f := siteToPoint) (filter_subset
    (farFrom P (d-(a+j+1))) V)
  exact ⟨hs h₁,hs h₂,h₃⟩

namespace Box

variable (B : Box L d K)

def middle (U S : Labels) := flowList B.points B.high (seedPts B.points U) S

theorem restricted_exact (U : Labels) :
    B.restricted U = ∑ S ∈ B.points.powerset, B.middle U S *
      ((Coins.paths [] B.low S).map fun b =>
        b.w * (4/5:ℝ)^Coins.changes B.low b * (if B.reaches b.cur then 1 else 0)).sum := by
  have h : ∀ e ∈ B.low, e.1 ∈ B.points ∧ e.2 ∈ B.points := by
    intro e he
    have he' := gates_inside _ _ _ _ _ e (List.mem_reverse.mp he)
    exact ⟨he'.1,he'.2.1⟩
  unfold restricted
  rw [B.sequence_split,flowList_append]
  exact Coins.restricted B.low h _ B.reaches

theorem restricted_fraction (h : Regime L d K) (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    B.restricted U ≤ B.midpoint U * exp (-penalty (d/8) B.k) := by
  obtain ⟨p,_,hk,hn⟩ := B.input_paths h U hu
  rw [←hk,←hn]
  refine p.branch.trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right p.norm (exp_pos _).le)
  rw [sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (history_decay p.size p.n (p.path a)) (p.pos a)

theorem cost (h : Regime L d K) (U : Labels) (hu : U ⊆ B.allowed.image siteToPoint) :
    B.restricted U ≤ B.midpoint U * (4/5:ℝ)^((1/512:ℝ)*d*B.k) := by
  have hp : 0 ≤ B.midpoint U := sum_nonneg fun S hS =>
    flowList_nonneg _ (fun R _ => seedPts_nonneg _ _ R) S hS
  refine (B.restricted_fraction h U hu).trans (mul_le_mul_of_nonneg_left ?_ hp)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4/5),
    show (4:ℝ)/5 = (5/4)⁻¹ by norm_num,log_inv,exp_le_exp]
  have hd := h.hd
  have h₁ : (d:ℝ) ≤ 16 * ((d/8:ℕ):ℝ) := by exact_mod_cast (by omega : d ≤ 16*(d/8))
  unfold penalty
  linarith [mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 5/4)) (Nat.cast_nonneg (α := ℝ) B.k))]

end Box

end
end Paper.ReviewSlide
