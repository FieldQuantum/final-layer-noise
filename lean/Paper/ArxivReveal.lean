import Paper.ArxivRevealOrder
import Paper.ReviewTensorBudget
import Paper.CycleCircuitHoleDefs

/-!
# SM S3, lines 321–400. Entire moving-window comparison

The sampler and its prefix law refer to individual sites. Each pair is
charged at the conditioning set determined by the chosen reveal order.
The finite-precision statement uses the actual binary implementation.
-/

set_option autoImplicit false
namespace Paper.ArxivReveal
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.Sampler
open Paper.CycleCircuit Paper.CycleCircuit.Reveal Paper.SpecialUnitary
noncomputable section

variable {L w d M : ℕ} {σ : ℕ → Fin 4} {p : (Site L → Bool) → ℝ}
  {T : Finset (Site L)} (A : Order T w)

/-- The two sums in SM 354 and 396 compose directly for the exact sweep. -/
theorem sliding (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) :
    tv (marginalDist p T) (rowSampler p T w) ≤ (∑ i ∈ T, deltaSite p T w i) / 2 ∧
    (∑ i ∈ T, deltaSite p T w i) / 2 ≤
      ∑ i ∈ T, ∑ j ∈ retainedOld T w i, delta p (known A i j) i j := by
  refine ⟨on_support (q := WindowRule.exactRule hp) hp hs w (fun _ _ _ _ => rfl),?_⟩
  rw [sum_div]
  exact sum_le_sum fun _ hi => site_reveals A hp hi

/-- Arbitrary normalized rounded suffix, with the transition cost
evaluated under the true retained-window records. -/
theorem rounded_reveals (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (q : WindowRule L) :
    tv (marginalDist p T) (q.law T w) ≤
      (∑ i ∈ T, ∑ j ∈ retainedOld T w i, delta p (known A i j) i j) +
        ∑ i ∈ T, BandChain.transitionCost p q (retainedWindow T w i) i :=
  (rounded_sliding hp hs q T w).trans (add_le_add (sliding A hp hs).2 le_rfl)

/-- Binary rounded contraction and transition budgets from SM 276–292.
The input includes any permitted approximation to each gate entry. -/
theorem born_budget {U : Gates σ L d} {ls : ReadoutSeeds.Table L} {ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (h : CyclePrecision.Accurate U (OracleInput.gateBits L d M) ls) :
    let p := born σ L d U
    let q := OracleInput.rule ls (OracleInput.bits (L*L) M)
    tv (marginalDist p T) (q.law T w) ≤
      (∑ i ∈ T, ∑ j ∈ retainedOld T w i, delta p (known A i j) i j) + ε/4 + ε/8 := by
  obtain ⟨h₁,h₂⟩ := sliding A (born_nonneg _ _ _ U) (born_sum _ _ _ U)
  exact (ReviewTensor.retained_budget hL hε hM h T w).trans
    (add_le_add (add_le_add (h₁.trans h₂) le_rfl) le_rfl)

/-- The same reveal sum under the SU(4) law of SM 402–408. In each
summand the pair and known set are fixed before averaging over gates. -/
theorem measured (hσ : DepthGeometry.Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) :
    let f := fun S => tv (marginalDist (measurement σ L d W S) T)
      (rowSampler (measurement σ L d W S) T w)
    let μ := productHaar (Index σ L d)
    Integrable f μ ∧ (∫ S, f S ∂μ) ≤
      ∑ i ∈ T, ∑ j ∈ retainedOld T w i, specialDelta σ L d W (known A i j) i j := by
  intro f μ
  have hf : Integrable f μ := by
    unfold f measurement
    simp only [state_absorb_singles hσ hL hd]
    exact (born_transfer (fun p => tv (marginalDist p T) (rowSampler p T w))
      (integrable_tv_retained T w) _).1
  let g := fun i j S => delta (measurement σ L d W S) (known A i j) i j
  have hg (i) (j) (hj : j ∈ retainedOld T w i) : Integrable (g i j) μ :=
    specialDelta_integrable hσ hL hd W (admissible A hj).2.2.1 i
  have hi (i) : Integrable (fun S => ∑ j ∈ retainedOld T w i, g i j S) μ :=
    integrable_finset_sum _ (hg i)
  refine ⟨hf,(integral_mono hf (integrable_finset_sum T (fun i _ => hi i)) ?_).trans_eq ?_⟩
  · intro S
    have hs : ∑ x, measurement σ L d W S x = 1 := by
      unfold measurement
      rw [state_absorb_singles hσ hL hd]
      exact born_sum _ _ _ _
    obtain ⟨h₁,h₂⟩ := sliding A (bornProb_nonneg _) hs
    exact h₁.trans h₂
  · rw [integral_finset_sum _ (fun i _ => hi i)]
    exact sum_congr rfl fun i _ => integral_finset_sum _ (hg i)

end
end Paper.ArxivReveal
