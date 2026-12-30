import Paper.EmpiricalPatchWindow
import Paper.EmpiricalNoise

/-!
# SM S9. Site-dependent readout masks

Every qubit can have a different pair of assignment error rates. We draw
the full mask independently with these rates, sum over the discarded
outcomes before predicting later bits, and restore them with the prescribed
bias. No common-rate thinning is needed.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch

open Finset FinalLayer Paper.ObservableMean Paper.Sampler Paper.Heterogeneous
noncomputable section

variable {X : Type} [DecidableEq X] [Fintype X]

def weight (γ : X → ℝ) (S : Finset X) : ℝ :=
  (∏ i ∈ S, γ i) * ∏ i ∈ univ \ S, (1-γ i)

theorem weight_nonneg {γ : X → ℝ} (hγ : ∀ i, γ i ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset X) : 0 ≤ weight γ S :=
  mul_nonneg (prod_nonneg fun i _ => (hγ i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (hγ i).2)

theorem weight_sum (γ : X → ℝ) : ∑ S, weight γ S = 1 := by
  have h := prod_add γ (fun i => 1-γ i) univ
  simpa [weight,powerset_univ] using h.symm

def fill (q : X → ℝ) (S : Finset X) := postKernel 0 (fun _ => 0) q S

theorem fill_stochastic {q : X → ℝ} (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (S : Finset X) :
    Stochastic (fill q S) := post_stochastic (fun _ => le_rfl) (fun _ => zero_le_one) hq S

theorem fill_value (q : X → ℝ) (S : Finset X) (z : ↥(univ \ S) → Bool) (y : X → Bool) :
    fill q S z y = if z = Sampler.restrict (univ \ S) y then
      ∏ i ∈ S, bit (q i) (y i) else 0 := by
  unfold fill postKernel
  rw [prod_ite,filter_mem_eq_inter,univ_inter,← sdiff_eq_filter]
  have h : (∏ i ∈ univ \ S, localKernel (extra 0 0) (q i)
      (pad (univ \ S) z i) (y i)) =
      if z = Sampler.restrict (univ \ S) y then (1 : ℝ) else 0 := by
    simp only [localKernel,extra,sub_self,zero_div,zero_mul,zero_add,sub_zero,one_mul,
      prod_boole]
    have he : (∀ i ∈ univ \ S, pad (univ \ S) z i = y i) ↔
        z = Sampler.restrict (univ \ S) y := by
      constructor
      · intro he
        funext i
        simpa [Sampler.restrict,pad,i.property] using he i i.property
      · rintro rfl i hi
        simp [Sampler.restrict,pad,hi]
    simp only [he]
  rw [h]
  split <;> simp

theorem expansion (γ q : X → ℝ) (x y : X → Bool) :
    productKernel γ q x y = ∑ S, weight γ S *
      fill q S (Sampler.restrict (univ \ S) x) y := by
  unfold productKernel localKernel
  rw [prod_add,powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib,fill_value,weight,prod_boole]
  have h : (∀ i ∈ univ \ S, x i = y i) ↔
      Sampler.restrict (univ \ S) x = Sampler.restrict (univ \ S) y := by
    constructor
    · exact fun h => funext fun i => h i i.property
    · exact fun h i hi => congrFun h ⟨i,hi⟩
  simp only [h]
  split <;> ring

theorem exact_mask (P : (X → Bool) → ℝ) (γ q : X → ℝ) :
    push P (productKernel γ q) =
      push (weight γ) (fun S => push (marginalDist P (univ \ S)) (fill q S)) := by
  funext y
  unfold push
  simp_rw [expansion,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have hm := marginal_mean P (univ \ S) (fun z => fill q S z y)
  unfold mean at hm
  rw [← mul_sum,hm,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def discard (e₀ e₁ : X → ℝ) (i : X) := e₀ i + e₁ i

def fillZero (e₀ e₁ : X → ℝ) (i : X) := 1 - e₀ i / (e₀ i + e₁ i)

omit [DecidableEq X] [Fintype X] in
theorem assignment_bounds {e₀ e₁ : X → ℝ}
    (h : ∀ i, 0 ≤ e₀ i ∧ 0 ≤ e₁ i ∧ e₀ i + e₁ i ≤ 1) (i : X) :
    discard e₀ e₁ i ∈ Set.Icc (0 : ℝ) 1 ∧ fillZero e₀ e₁ i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h₀,h₁,hs⟩ := h i
  have hp := add_nonneg h₀ h₁
  refine ⟨⟨hp,hs⟩,sub_nonneg.mpr ?_,sub_le_self _ (div_nonneg h₀ hp)⟩
  rcases hp.eq_or_lt with hz | ht
  · rw [← hz, div_zero]
    exact zero_le_one
  · exact (div_le_one ht).mpr (le_add_of_nonneg_right h₁)

theorem directional_mask (P : (X → Bool) → ℝ) (e₀ e₁ : X → ℝ) :
    push P (fun x y : X → Bool => ∏ i, assignment (e₀ i) (e₁ i) (x i) (y i)) =
      push (weight (discard e₀ e₁)) (fun S =>
        push (marginalDist P (univ \ S)) (fill (fillZero e₀ e₁) S)) :=
  exact_mask P _ _

end
end Paper.Empirical.Patch
