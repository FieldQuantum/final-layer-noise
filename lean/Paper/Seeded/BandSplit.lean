import Paper.Seeded.BandSum
import Paper.Seeded.MainTheorems

/-!
# Freeze the exterior mask before using the representative coupling

ArXiv SM 'sm:bands'. The retained block prefix is determined by the losses
outside Y. The observed sites in Y are determined by the losses inside Y.
The Bernoulli factorization below includes the endpoint rates 0 and 1.
No step conditions on a mask of positive probability.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandSplit

open Finset FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.CoarseGrid Paper.Seeded.SingleSiteConcrete Paper.Seeded.MainTheorems
open Paper.Seeded.BandGeometry Paper.Seeded.BandSum

noncomputable section

/-- For two disjoint sets Y and P, the restriction of the retained set to P
cannot depend on losses inside Y. -/
private theorem exterior {V : Type} [DecidableEq V] [Fintype V]
    {Y P S : Finset V} (hd : Disjoint Y P) (hs : S ⊆ Y) (R : Finset V) :
    (univ \ (R ∪ S)) ∩ P = P \ R := by
  ext j
  by_cases h : j ∈ P
  · have hn : j ∉ S := fun hj => disjoint_left.mp hd (hs hj) h
    simp [h, hn]
  · simp [h]

/-- The interior record ignores all losses outside Y. -/
private theorem interior {V : Type} [DecidableEq V] [Fintype V]
    {Y R : Finset V} (hr : R ⊆ univ \ Y) (S : Finset V) :
    (univ \ (R ∪ S)) ∩ Y = Y \ S := by
  ext j
  by_cases hj : j ∈ Y
  · have hn : j ∉ R := fun h => (mem_sdiff.mp (hr h)).2 hj
    simp [hj, hn]
  · simp [hj]

/-- A bound uniform in the exterior record gives the corresponding
unconditional block estimate. The inner weight is exactly the one in
'Paper.Seeded.SingleSiteConcrete.lower_half_mask_coupling'. -/
theorem split_bound {L d w : ℕ} {i : Site L} {γ G : ℝ}
    (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ∀ B : Finset (Site L), B ⊆ blockPrefix d w i →
      (∑ S ∈ (earlier d w (bandRow d i)).powerset,
        maskWeightOn (earlier d w (bandRow d i)) γ S *
          meanResidual L d B (earlier d w (bandRow d i) \ S) i) ≤ G) :
    (∑ S, maskWeight γ S * blockMean L d w i S) ≤ G := by
  let Y : Finset (Site L) := earlier d w (bandRow d i)
  let P := blockPrefix d w i
  have hYP : Disjoint Y P := disjoint_earlier_blockPrefix hd hN w i
  have htot : (∑ R ∈ (univ \ Y).powerset, maskWeightOn (univ \ Y) γ R * G) = G := by
    rw [← sum_mul, maskWeightOn_sum_one, one_mul]
  rw [maskWeight_split Y γ (blockMean L d w i)]
  refine le_trans (sum_le_sum ?_) htot.le
  intro R hr
  apply mul_le_mul_of_nonneg_left _ (maskWeightOn_nonneg hg hg')
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (h (P \ R) sdiff_subset)
  intro S hs
  unfold blockMean
  rw [exterior hYP (mem_powerset.mp hs) R, interior (mem_powerset.mp hr) S]

end
end Paper.Seeded.BandSplit
