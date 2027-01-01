import Paper.RouteInteriorBias

/-!
# S8. Two separate factorizations for the selected interior sites
-/

set_option autoImplicit false

namespace Paper.RouteInterior
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.SpecialUnitary Paper.SquareFar Paper.SquareFar.Scheduled
open Paper.ChannelsConcrete (noisyBorn depolarizingChannel)
open scoped Paper.SquareFar
noncomputable section

variable {L d : ℕ} {σ : ℕ → Fin 4} {γ : ℝ}

open Paper.Sampler (marginalDist)

/-- Write the one-site factor using the two actual readout probabilities. -/
theorem binary_factor (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) (U : Ensemble σ L d)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    affinity (zeroProb σ d γ i U) = ∑ b, Real.sqrt
      (single (noisyBorn (depolarizingChannel γ h0 h1)
        (CycleCircuit.state σ L d (embed U))) i b / 2) := by
  rw [noisyBorn_depolarizing, Fintype.sum_bool, add_comm]
  let p := depol γ (CycleCircuit.born σ L d (embed U))
  have hh := single_sum (depol_sum γ (CycleCircuit.born_sum σ L d (embed U))) i
  rw [Fintype.sum_bool] at hh
  have he : 1 - single p i false = single p i true := by
    unfold p
    linarith
  change affinity (single p i false) = Real.sqrt (single p i false / 2) +
    Real.sqrt (single p i true / 2)
  simp only [affinity,he,div_eq_mul_inv,one_mul]

/-- The first factorization is pointwise in the circuit. The second uses
the separate locality and disjointness hypotheses under the gate integral. -/
theorem overlap_of_effects (σ : ℕ → Fin 4) (J : Finset (Site L))
    (h0 : 0 ≤ γ) (hg : γ ≤ 1/3)
    (hd : Pairwise (fun i j : ↥J => Disjoint (keys σ d i.val) (keys σ d j.val)))
    (hf : ∀ (U : CycleCircuit.Gates σ L d) (h1 : γ ≤ 1) (z : ↥J → Bool),
      let N := depolarizingChannel γ h0 h1
      let P := noisyBorn N (CycleCircuit.state σ L d U)
      marginalDist P J z = ∏ i : ↥J, single P i.val (z i) ∧
      ∀ i : ↥J, ∀ W : CycleCircuit.Gates σ L d, (∀ k ∈ keys σ d i.val, U k = W k) →
        single P i.val (z i) = single (noisyBorn N (CycleCircuit.state σ L d W)) i.val (z i)) :
    let μ := productHaar (CycleCircuit.Index σ L d)
    let f := fun (i : ↥J) (U : Ensemble σ L d) => affinity (zeroProb σ d γ i.val U)
    (∀ U, 1 - distance σ L d γ U ≤ ∏ i, f i U) ∧
    (∫ U, ∏ i, f i U ∂μ) = (∏ i, ∫ U, f i U ∂μ) ∧
    1 - meanTV σ L d γ ≤ (∏ i, ∫ U, f i U ∂μ) ∧
    (∏ i, ∫ U, f i U ∂μ) ≤ (1 - gap d)^J.card := by
  intro μ f
  have h1 : γ ≤ 1 := by linarith
  have hpoint (U : Ensemble σ L d) : 1 - distance σ L d γ U ≤ ∏ i, f i U := by
    rw [show (∏ i, f i U) = ∏ i ∈ J, affinity (zeroProb σ d γ i U) from
      prod_coe_sort J (fun i => affinity (zeroProb σ d γ i U))]
    refine product_overlap (depol_nonneg h0 h1 (CycleCircuit.born_nonneg σ L d (embed U)))
      (depol_sum γ (CycleCircuit.born_sum σ L d (embed U))) J ?_
    intro z
    have he := (hf (embed U) h1 z).1
    rw [noisyBorn_depolarizing] at he
    exact he
  have hind : (∫ U, ∏ i, f i U ∂μ) = ∏ i, ∫ U, f i U ∂μ := by
    apply integral_prod_local haarSU4 (fun i : ↥J => keys σ d i.val) f
    · exact fun _ _ _ _ h => hd h
    intro i _ U W hw
    have he := (hf (embed U) h1 (fun _ => false)).2 i (embed W)
      (fun k hk => congrArg Subtype.val (hw k hk))
    simp only [noisyBorn_depolarizing] at he
    exact congrArg affinity he
  refine ⟨hpoint,hind,?_,?_⟩
  · have hi : Integrable (fun U => ∏ i, f i U) μ :=
      (continuous_finset_prod _ fun i _ =>
        continuous_affinity.comp (continuous_zeroProb σ d γ i.val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [← hind]
    have he := integral_mono ((integrable_const (1:ℝ)).sub (distance_integrable σ L d γ)) hi hpoint
    simp only [Pi.sub_apply] at he
    rw [integral_sub (integrable_const _) (distance_integrable σ L d γ),
      integral_const, measureReal_univ_eq_one, one_smul] at he
    exact he
  · rw [← Fintype.card_coe J, ← card_univ, ← prod_const]
    exact prod_le_prod (fun _ _ => integral_nonneg fun _ => affinity_nonneg _)
      (fun i _ => affinity_gap σ d i.val h0 hg)

end
end Paper.RouteInterior
