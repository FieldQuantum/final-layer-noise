import Paper.ContourPressureClasses

/-!
# Total pressure of a contour catalogue

The geometric inputs are sufficient as upper bounds, since a catalogue
can be covered by the five classes with repetitions. In the scaled
problem we keep the geometric boundary contribution separate from the
temperature-dependent baseline.
-/

set_option autoImplicit false

namespace Paper.ContourPressure
open Finset Real Paper.DepthProof Paper.DepthCount.Walk Paper.DepthNumbers

noncomputable section
variable {α : Type*} [DecidableEq α] {len : α → ℕ} {S : Finset α}
  {c : ℕ} {x A A₀ P P₀ J J₀ B ℓ : ℝ}

private theorem sum_pair {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) {a b : Finset α} {U V : ℝ}
    (ha : ∑ i ∈ a, f i ≤ U) (hb : ∑ i ∈ b, f i ≤ V) :
    ∑ i ∈ a ∪ b, f i ≤ U + V := by
  refine le_trans ?_ (add_le_add ha hb)
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hf i)

/-- The scaled sum of surviving contour weights. -/
theorem Counts.weighted (h : Counts len S c A P J) (hc : Scheduled c) (hx : 1 ≤ x)
    (hA : A ≤ A₀*x^4) (hP : P ≤ P₀*x^2) (hJ : J ≤ J₀)
    (hA₀ : 0 ≤ A₀) (hP₀ : 0 ≤ P₀) (hJ₀ : 0 ≤ J₀) :
    ∑ i ∈ S, exp (-(theta c + shift x) * len i) ≤ A₀*c0 c + P₀*c1 c + J₀*c2 c := by
  obtain ⟨a,b,u,v,e,hS,ha,hb,hu,hv,he,hct⟩ := h
  have wa := short_loops hx hA hA₀ ha fun m => (hct m).1
  have wb := long_loops hc hx hA hA₀ hb fun m => (hct m).2.1
  have wu := short_arcs hx hP hP₀ hu fun m => (hct m).2.2.1
  have wv := long_arcs hc hx hP hP₀ hv fun m => (hct m).2.2.2.1
  have we := exceptional_arcs hc hx hJ hJ₀ he fun m => (hct m).2.2.2.2
  have hf : ∀ i : α, 0 ≤ exp (-(theta c + shift x) * len i) := fun _ => (exp_pos _).le
  refine le_trans (sum_le_sum_of_subset_of_nonneg hS fun i _ _ => hf i) ?_
  refine (sum_pair hf (sum_pair hf (sum_pair hf (sum_pair hf wa wb) wu) wv) we).trans_eq ?_
  unfold c0 c1
  simp only [mul_add A₀, mul_add P₀, add_assoc]

theorem turn_cost_nonneg (hc : Scheduled c) : 0 ≤ c2 c := by
  have hr := ratio_pos c
  have hd := sub_pos.mpr (ratio_lt_one hc)
  unfold c2
  positivity

/-- The printed slope 0.310741 suffices even when rounding the boundary
charge up to 0.35. -/
theorem boundary_cost (hc : Scheduled c) (hℓ : 1320 ≤ ℓ)
    (hcost : c1 c + 4*c2 c/1320 < 310741/1000000) :
    ℓ * c1 c + 4*c2 c ≤ 35/100 * ℓ := by
  have hp : 0 ≤ ℓ := by linarith
  have hj := mul_le_mul_of_nonneg_right hℓ (turn_cost_nonneg hc)
  have hs := mul_le_mul_of_nonneg_left hcost.le hp
  linarith only [hj, hs, hp]

/-- Pressure for a fixed temperature code, with the two finite numerical
inequalities separated from the counting and geometric inputs. -/
theorem Counts.pressure_bound (h : Counts len S c A P J) (hc : Scheduled c)
    (hx : 1 ≤ x) (hB : 0 ≤ B) (hℓ : 1320 ≤ ℓ)
    (hA : A ≤ 487872000^2*x^4)
    (hP : P ≤ 4*487872000*x^2 + B*ℓ) (hJ : J ≤ 4+4*B)
    (hcost : c1 c + 4*c2 c/1320 < 310741/1000000)
    (hbase : log 2 + 487872000^2 * c0 c + 4*487872000*c1 c + 4*c2 c ≤
      (pressure ((c : ℚ)/1000) : ℝ)) :
    log 2 + (∑ i ∈ S, exp (-(theta c + shift x) * len i)) ≤
      (pressure ((c : ℚ)/1000) : ℝ) + 35/100*B*ℓ := by
  have hp : 0 ≤ ℓ := by linarith
  have hP' : P ≤ (4*487872000 + B*ℓ)*x^2 := by
    rw [add_mul]
    exact hP.trans (add_le_add le_rfl (le_mul_of_one_le_right
      (mul_nonneg hB hp) (one_le_pow₀ hx)))
  have hs := h.weighted hc hx hA hP' hJ (by norm_num) (by positivity) (by positivity)
  have ht := mul_le_mul_of_nonneg_left (boundary_cost hc hℓ hcost) hB
  linarith only [hs, hbase, ht]

end
end Paper.ContourPressure
