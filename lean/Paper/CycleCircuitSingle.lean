import Paper.CycleCircuitRecord
import Paper.CycleCircuitCost

/-!
# Single-site deletion on a cyclic schedule

The single-deletion comparison takes place after averaging over the independent
gate occurrences. First we prove it for an arbitrary family of pure states
that absorbs output rotations by left multiplication on those gates. We
then instantiate that argument for the open-boundary four-matching circuits.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset MeasureTheory FinalLayer
open Paper.HaarMeasure Paper.Circuit Paper.Sampler Paper.SphereAxis Paper.DepthGeometry
open Paper.SingleSiteConcrete (blockSingles combineRecord pauliA pauliB)
noncomputable section

theorem continuous_absorbFactor {V : Type} [DecidableEq V]
    (es : List (V × V)) (ht : ∀ v : V, (touchingIndices es v).Nonempty) :
    Continuous (absorbFactor es ht) := by
  refine continuous_pi fun k => ?_
  unfold absorbFactor
  refine Continuous.mul ?_ ?_
  · split_ifs
    · exact continuous_liftLeft.comp (continuous_apply _)
    · exact continuous_const
  · split_ifs
    · exact continuous_liftRight.comp (continuous_apply _)
    · exact continuous_const

theorem continuous_blockSingles {V : Type} [DecidableEq V] (Blk : Finset V)
    {m : ℕ} (enum : Fin m ≃ ↥Blk) : Continuous (blockSingles Blk enum) := by
  refine continuous_pi fun v => ?_
  unfold blockSingles
  by_cases hv : v ∈ Blk
  · simp only [hv, ↓reduceDIte]; exact continuous_apply _
  · simp only [hv, ↓reduceDIte]; exact continuous_const

/-- Single-site comparison on any finite family of wires admitting absorption
under the actual product Haar law. -/
theorem absorbing_singleData {V I : Type} [Fintype I] [Fintype V] [DecidableEq V]
    (ψ : (I → Gate EdgeSpace) → State V)
    (A : (V → Gate Qubit) → I → Gate EdgeSpace) (hA : Continuous A)
    (ha : ∀ W U, applyAllSingles W (ψ U) = ψ (fun k => A W k * U k))
    {M : ℕ} (B Yext Blk : Finset V) {i : V}
    (hB : Disjoint Blk B) (hY : Disjoint Blk Yext) (hi : i ∉ Blk)
    (hpos : 0 < Blk.card) (hM : Blk.card ≤ M)
    (hst : ∀ b y, Statistic (fun U =>
      residualTable (bornProb (ψ U)) B (Yext ∪ Blk) i b y)) :
    let F := fun C => ∫ U, residualNorm (residualTable (bornProb (ψ U)) B C i) ∂circuitHaar I
    SingleData M
      ((∑ v ∈ Blk, F (Yext ∪ Blk.erase v)) / (Blk.card : ℝ))
      (F (Yext ∪ Blk)) (F Yext) := by
  intro F
  let m := Blk.card
  let enum : Fin m ≃ ↥Blk := (Fintype.equivFinOfCardEq (Fintype.card_coe Blk)).symm
  let R := A ∘ blockSingles Blk enum
  let T := fun U => recordTable B Yext Blk enum i (bornProb (ψ U))
  have hR : Measurable R := (hA.comp (continuous_blockSingles Blk enum)).measurable
  have hsd := SingleData.gates (M := M) haarU2 concreteAxisLaw haarU4 m hpos hM R hR
    measurable_dirU2 T
    (fun z s => hst z.1 (combineRecord enum z.2 s))
    (fun U => recordPauliCoeff B Yext Blk enum i (ψ U))
    (fun _ _ P k => pauliA (P k))
    (fun _ _ P k => pauliB (P k))
    (fun x U z => by
      have he : ψ (leftAction R x U) = applyAllSingles (blockSingles Blk enum x) (ψ U) :=
        (ha _ U).symm
      unfold T
      rw [he]
      exact recordTable_rotated enum hB hY hi x (ψ U) z)
  have hnorm :
      (∫ U, ∑ z, tableNorm (T U z) ∂Measure.pi (fun _ : I => haarU4)) =
      F (Yext ∪ Blk) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U =>
      sum_tableNorm_recordTable enum hY.symm i (bornProb (ψ U)))
  have hall :
      (∫ U, ∑ z, eraseAll (T U z) ∂Measure.pi (fun _ : I => haarU4)) = F Yext :=
    integral_congr_ae (Filter.Eventually.of_forall fun U =>
      sum_eraseAll_recordTable enum hY.symm i (bornProb (ψ U)))
  have hone :
      (∑ k : Fin m, ∫ U, ∑ z, eraseOne (T U z) k ∂Measure.pi (fun _ : I => haarU4)) =
      ∑ v ∈ Blk, F (Yext ∪ Blk.erase v) := by
    refine Finset.sum_bij (fun k _ => (enum k).1) ?_ ?_ ?_ ?_
    · intro k _; exact (enum k).2
    · intro k₁ _ k₂ _ heq; exact enum.injective (Subtype.ext heq)
    · intro v hv; exact ⟨enum.symm ⟨v, hv⟩, mem_univ _, by simp⟩
    · intro k _
      exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
        sum_eraseOne_recordTable enum hY.symm i k (bornProb (ψ U)))
  rwa [hnorm, hall, hone] at hsd

theorem concrete_block_singleData {σ : ℕ → Fin 4} {L d M : ℕ}
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (B Yext Blk : Finset (Site L)) {i0 : Site L}
    (hB_disj : Disjoint Blk B) (hY_disj : Disjoint Blk Yext) (hi_disj : i0 ∉ Blk)
    (hpos : 0 < Blk.card) (hM : Blk.card ≤ M) :
    SingleData M
      ((∑ v ∈ Blk, meanResidual σ L d B (Yext ∪ Blk.erase v) i0) / (Blk.card : ℝ))
      (meanResidual σ L d B (Yext ∪ Blk) i0)
      (meanResidual σ L d B Yext i0) :=
  absorbing_singleData (state σ L d) _
    (continuous_absorbFactor _ (edges_touching_nonempty hσ hL hd))
    (state_absorb_singles hσ hL hd) B Yext Blk hB_disj hY_disj hi_disj hpos hM
    (residualTable_statistic B (Yext ∪ Blk) i0)

end
end Paper.CycleCircuit
