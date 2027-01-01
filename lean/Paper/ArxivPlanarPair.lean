import Paper.ArxivPlanarSigned

/-!
# SM S3. From joint marks to the two-point estimate

The first bound uses only the Walsh inversion and the pointwise signed
identity. The joint estimate enters in `measured_cover`. The component
counts in `measured_pair` use distinct rows or distinct columns, with
no condition on distances between prescribed unread blocks.
-/

set_option autoImplicit false
namespace Paper.ArxivPlanar
open Finset MeasureTheory Real FinalLayer Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit
open Paper.ReviewSlide (block)
open Paper.ReviewWhole (factor allNear beta)
open Paper.ShellCut (flipMeasure table marginal marginal_nonneg)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)} {P : Labels} {q : ℝ}

theorem measured_cost (σ : ℕ → Fin 4) (hd : 1 ≤ d) (hk : 1 ≤ K)
    (hn : 1 ≤ ReviewSlide.count L d K) (hp : P ⊆ grid (ReviewSlide.count L d K))
    (hu : ∀ x : ↥M, block L d K x.val ∉ P) (i j : ↥M) :
    pairMean (flipMeasure σ L d M) (fun u => marginal σ L d M u.1) Prod.snd i j ≤
      (∫ u, rootCost (table σ L d M) i j (weight d K i j P) u ∂flipMeasure σ L d M) / 2 := by
  have he (U : Gates σ L d) (z : ↥M → Bool) : 0 ≤ entry (marginal σ L d M U) z :=
    div_nonneg (mul_nonneg (by positivity) (marginal_nonneg σ L d M U z)) (by norm_num)
  have hi := cost_integrable (ν := flipMeasure σ L d M)
    (ShellCut.table_stat σ L d M) i j (weight d K i j P)
  rw [pairMean,← integral_div]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall ?_) (hi.div_const _)
    (Filter.Eventually.of_forall ?_)
  · rintro ⟨U,z⟩
    exact mul_nonneg (add_nonneg (add_nonneg (add_nonneg (he U _) (he U _)) (he U _))
      (he U _)) (abs_nonneg _)
  · rintro ⟨U,z⟩
    dsimp only [cellEntries]
    rw [weighted_cov,rootCost,determinant hd hk hn hp hu]
    exact remove_denominator (he U _) (he U _) (he U _) (he U _)

/-- Keep the product of the two partition sums. The overlap bound uses
the cardinality of the union, with no independence hypothesis. -/
theorem measured_cover (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    {i j : ↥M} (H : Joint (flipMeasure σ L d M) (table σ L d M) i j
      (grid (ReviewSlide.count L d K)) (marks d K) q) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let R := blockGap (block L d K i.val) (block L d K j.val)
    let z := √(2*q)
    let X := partitionZ (grid (ReviewSlide.count L d K)) (truth (largeEvent R)) z
    let Y := partitionZ (grid (ReviewSlide.count L d K)) (truth (allNear P)) z
    let D := ∫ u, rootCost (table σ L d M) i j (weight d K i j P) u ∂flipMeasure σ L d M
    pairMean (flipMeasure σ L d M) (fun u => marginal σ L d M u.1) Prod.snd i j ≤ D/2 ∧
      D/2 ≤ 4 * (X + Y + X*Y) := by
  intro R z X Y D
  have h := ReviewWhole.union_bound H hq hq' (Real.sqrt_nonneg (2*q))
    (Real.sq_sqrt (by positivity : 0 ≤ 2*q)).symm.le R P
  refine ⟨measured_cost σ hd hk hn hp hu i j,?_⟩
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by
    change 8 * (X + Y + X*Y) / 2 = _
    ring)

/-- The manuscript's decay rates log 2 per block of separation and
|log z|/12 per unread block. The trivial short-distance range is included. -/
theorem measured_pair (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (hs : separate P) {i j : ↥M} (H : Joint (flipMeasure σ L d M) (table σ L d M) i j
      (grid (ReviewSlide.count L d K)) (marks d K) q) (hq : 0 < q) (hq' : q ≤ exp (-49)) :
    let R := blockGap (block L d K i.val) (block L d K j.val)
    pairMean (flipMeasure σ L d M) (fun u => marginal σ L d M u.1) Prod.snd i j ≤
      32 * factor q (ReviewSlide.count L d K) R P.card := by
  obtain ⟨h₁,h₂⟩ := measured_cover hd hk hn hp hu H hq.le
    (hq'.trans (exp_le_one_iff.mpr (by norm_num)))
  exact ReviewWhole.two_terms hq hq' hs (RouteRectangles.pair_le_one σ d i j) (h₁.trans h₂)

/-- The stronger unit distance rate used in the band argument follows
from the same two terms and the same dense/sparse joint estimate. -/
theorem measured_rates (hd : 1 ≤ d) (hk : 1 ≤ K) (hn : 1 ≤ ReviewSlide.count L d K)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (hs : separate P) {i j : ↥M} (H : Joint (flipMeasure σ L d M) (table σ L d M) i j
      (grid (ReviewSlide.count L d K)) (marks d K) q) (hq : 0 < q) (hq' : q ≤ exp (-49)) :
    let R := blockGap (block L d K i.val) (block L d K j.val)
    let z := √(2*q)
    let X := partitionZ (grid (ReviewSlide.count L d K)) (truth (largeEvent R)) z
    let Y := partitionZ (grid (ReviewSlide.count L d K)) (truth (allNear P)) z
    let e := pairMean (flipMeasure σ L d M) (fun u => marginal σ L d M u.1) Prod.snd i j
    e ≤ 4 * (2*X + Y) ∧
    e ≤ 32 * ((ReviewSlide.count L d K:ℝ)^2 * exp (-(R:ℝ)) + exp (-beta z * P.card)) := by
  obtain ⟨h₁,h₂⟩ := measured_cover hd hk hn hp hu H hq.le
    (hq'.trans (exp_le_one_iff.mpr (by norm_num)))
  exact RouteRectangles.two_shapes hq hq' hs (RouteRectangles.pair_le_one σ d i j) (h₁.trans h₂)

end
end Paper.ArxivPlanar
