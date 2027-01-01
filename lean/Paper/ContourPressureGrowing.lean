import Paper.ContourPressureSchedule
import Paper.DepthProofTilt

/-!
# Pressure in the forward recursion

Alignment and the potential upper bound are used only for labels with
positive coefficient. Restricting to this support before interpolation
preserves both moments exactly, including when every coefficient vanishes.
-/

set_option autoImplicit false
namespace Paper.ContourPressure
open Finset Real Paper.DepthProof Paper.DepthCount.Walk Paper.DepthNumbers
open FinalLayer Paper.SwapScheduleConcrete
open Paper.DepthGeometry (Aligned Cyclic disagreements)
open scoped Classical

noncomputable section

variable {σ : ℕ → Fin 4} {i : ℕ} {V W : Labels} {es : List Edge}
  {x B ℓ Y : ℝ} {a : Labels → ℝ}

theorem shifted_pos (hx : 1 ≤ x) {θ : ℚ} (ht : θ ∈ temperatures) :
    0 < (θ:ℝ)+shift x := by
  obtain ⟨c,hc,rfl⟩ := code_of_temperature ht
  have hc' : 0 < c := lt_of_lt_of_le (by decide) (code_ge hc)
  exact add_pos_of_pos_of_nonneg (by positivity) (shift_nonneg hx)

/-- The forward exponential moment for an actual growing region. -/
theorem SlicePressure.growing_step (hpress : SlicePressure W (σ i) x B ℓ)
    (hσ : Cyclic σ) (g : IsLayer V (σ (i+1)) es) (hw : W ⊆ V)
    (hx : 1 ≤ x) (ha : ∀ S ∈ W.powerset, 0 ≤ a S)
    (hal : ∀ S ∈ W.powerset, 0 < a S → Aligned W S (σ i))
    (hp : ∀ T ∈ W.powerset, (∑ S ∈ W.powerset, a S * (1/2:ℝ)^((S \ T) ∪ (T \ S)).card) ≤ 1)
    (θ : ℚ) (ht : θ ∈ temperatures)
    (hpot : (∑ S ∈ W.powerset, a S * exp ((κ:ℝ) * potential σ i W S)) ≤ exp Y) :
    (∑ S ∈ W.powerset, a S * grow (V \ W).toList
      (evalList es (fun T => exp ((κ:ℝ) * potential σ (i+1) V T))) S) ≤
      exp (mix (kind σ i) ((θ:ℝ)+shift x) Y ((pressure θ:ℝ) + 35/100*B*ℓ)
        + 364/1000 * (V \ W).card) := by
  let t := W.powerset.filter fun S => 0 < a S
  have hsum (f : Labels → ℝ) :
      (∑ S ∈ t, a S * f S) = ∑ S ∈ W.powerset, a S * f S := by
    refine sum_subset (filter_subset _ _) ?_
    intro S hS hn
    have hle : a S ≤ 0 := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hS,h⟩)
    rw [le_antisymm hle (ha S hS), zero_mul]
  have align : ∀ S ∈ t, Aligned W S (σ i) :=
    fun S hS => hal S (mem_filter.mp hS).1 (mem_filter.mp hS).2
  have nonneg : ∀ S ∈ t, 0 ≤ a S := fun _ hS => (mem_filter.mp hS).2.le
  refine forward_step (kind σ i) (shifted_pos hx ht) nonneg
    (Φ := potential σ i W) (u := fun S => disagreements W S)
    (fun S hS => potential_aligned hσ (align S hS)) ?_ ?_ ?_
  · exact (hsum (fun S => exp ((κ:ℝ)*potential σ i W S))).trans_le hpot
  · exact (hsum (fun S => exp (-((θ:ℝ)+shift x) * disagreements W S))).trans_le
      (hpress ha hal hp θ ht)
  · rw [← hsum (grow (V \ W).toList
      (evalList es (fun T => exp ((κ:ℝ) * potential σ (i+1) V T))))]
    refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (nonneg S hS)
    exact growing_tilt hσ g hw (mem_powerset.mp (mem_filter.mp hS).1) (align S hS)

end
end Paper.ContourPressure
