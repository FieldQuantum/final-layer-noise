import Paper.RouteEstimatesSchedule

/-!
# SM S10. Last-row display under the rectangular SU(4) ensemble

The circuit average uses the normalized product Haar measure. The default
mask average uses all k-subsets of the entire lattice, including sites
in the final row. The Bernoulli version uses the independent replacement
mass of each mask.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rectangle

open Finset MeasureTheory Paper.ObservableMean
open Paper.SpecialUnitary (productHaar)
open FinalLayer (maskWeight)
noncomputable section

variable {r c k : ℕ} {q : Masks r c → ℝ}

def circuitMean (q : Masks r c → ℝ) (d w : ℕ) (U : Ensemble r c d) :=
  mean q (fun S => mean (born r c d U) (rowChange (born r c d U) S w))

theorem circuit_range (hr : 0 < r) (hc : 0 < c) (hq : ∀ S, 0 ≤ q S)
    (sq : ∑ S, q S = 1) (d w : ℕ) (U : Ensemble r c d) :
    circuitMean q d w U ∈ Set.Icc (0:ℝ) 1 := by
  unfold circuitMean
  simp_rw [ideal_row]
  have h := row_range hr hc (born_nonneg U) (born_sum U)
  exact ⟨sum_nonneg fun S _ => mul_nonneg (hq S) (h S w).1,
    (sum_le_sum fun S _ => mul_le_of_le_one_right (hq S) (h S w).2).trans sq.le⟩

theorem haar_display (r c d w : ℕ) (q : Masks r c → ℝ) :
    let μ := productHaar (Index r c d)
    Integrable (circuitMean q d w) μ ∧
    (∫ U, circuitMean q d w U ∂μ) =
      (1/(c:ℝ)) * ∑ i ∈ bottom r c, ∫ U,
        mean q (fun S => delta (born r c d U) S w i) ∂μ :=
  integral_display _ (born_measurable r c d) born_nonneg born_sum q w

theorem fixed_haar (hr : 0 < r) (hc : 0 < c) (hk : k ≤ r*c) (d w : ℕ) :
    let μ := productHaar (Index r c d)
    let f := circuitMean (fixed (r := r) (c := c) k) d w
    IsProbabilityMeasure μ ∧ (∑ S : Masks r c, fixed k S) = 1 ∧
    (∀ U, f U ∈ Set.Icc (0:ℝ) 1) ∧ Integrable f μ ∧
    (∫ U, f U ∂μ) = (1/(c:ℝ)) * ∑ i ∈ bottom r c, ∫ U,
      (∑ S ∈ (univ : Masks r c).powersetCard k, delta (born r c d U) S w i) /
        (r*c).choose k ∂μ := by
  have h := haar_display r c d w (fixed k)
  simp_rw [fixed_mean] at h
  exact ⟨inferInstance,fixed_sum hk,circuit_range hr hc (fixed_nonneg k) (fixed_sum hk) d w,h⟩

theorem bernoulli_haar (hr : 0 < r) (hc : 0 < c) {γ : ℝ} (hg : γ ∈ Set.Icc (0:ℝ) 1)
    (d w : ℕ) :
    let μ := productHaar (Index r c d)
    let f := circuitMean (maskWeight (I := Cell r c) γ) d w
    IsProbabilityMeasure μ ∧ (∑ S : Masks r c, maskWeight γ S) = 1 ∧
    (∀ U, f U ∈ Set.Icc (0:ℝ) 1) ∧ Integrable f μ ∧
    (∫ U, f U ∂μ) = (1/(c:ℝ)) * ∑ i ∈ bottom r c, ∫ U,
      mean (maskWeight γ) (fun S => delta (born r c d U) S w i) ∂μ :=
  ⟨inferInstance,bernoulli_sum γ,circuit_range hr hc (bernoulli_nonneg hg)
    (bernoulli_sum γ) d w,haar_display r c d w (maskWeight γ)⟩

/-- At depth six the independently paired mask-record observations and
at depth eight the full set of record-mask pairs have these expectations. -/
theorem record_designs (hk : k ≤ r*c) (d w : ℕ) (U : Ensemble r c d)
    {M B : ℕ} (hm : 0 < M) (hb : 0 < B) :
    let P := born r c d U
    let q := fixed (r := r) (c := c) k
    mean (iid (joint q (fun _ => P)))
      (fun a : Fin M → Masks r c × (Cell r c → Bool) =>
        empirical (fun t => rowChange P t.1 w t.2) a) = circuitMean q d w U ∧
    mean (joint (iid q) (fun _ => iid P))
      (fun t : (Fin B → Masks r c) × (Fin M → Cell r c → Bool) =>
        crossed P w t.1 t.2) = circuitMean q d w U := by
  intro P q
  exact ⟨(fresh (fixed_sum hk) (born_sum U) w hm).trans (mask_average P q w).symm,
    (shared (fixed_sum hk) (born_sum U) w hm hb).trans (mask_average P q w).symm⟩

end
end Paper.RouteEstimates.Rectangle
