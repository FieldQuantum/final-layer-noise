import Paper.RouteRectanglesDistance
import Paper.CycleCircuitLightCone
import Paper.RouteRectanglesPhysical
import Paper.GroupCostReveal

/-!
# From S3 rectangles to the signed boundary and the physical pair

The local-moment condition uses the light cones of the same cyclic
circuit as the joint estimate. The signed exchange is applied first,
then the total mass bound and the two shape sums.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CircuitDisintegration Paper.CoarseGrid Paper.CycleCircuit
open Paper.ReviewWhole (factor small_activity allNear longFlag nearFlag beta)
open Paper.ReviewWhole.Variable (Width defects q q_small)
open Paper.ReviewSlide (block block_in_grid non_touch_blocks_dist_gt_2d)
open Paper.ShellCut (flipMeasure marginal table walsh_marginal marginal_nonneg)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)}

theorem local_moments (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ ReviewSlide.count L d K)
    (M : Finset (Site L)) (U : Gates σ L d) :
    LocalMoments (fun x : ↥M => block L d K x.1) (walsh (marginal σ L d M U)) := by
  intro A B hdisj
  rw [walsh_marginal,walsh_marginal,walsh_marginal,image_union]
  refine CycleCircuit.localMoments σ L d U (block L d K)
    (fun _ _ => non_touch_blocks_dist_gt_2d hd hK hN) (A.image Subtype.val) (B.image Subtype.val) ?_
  intro x hx y hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  exact hdisj x hx' y hy'

theorem pair_le_one (σ : ℕ → Fin 4) (d : ℕ) (i j : ↥M) :
    pairMean (flipMeasure σ L d M) (fun u => marginal σ L d M u.1) Prod.snd i j ≤ 1 := by
  let Ω := Gates σ L d × (↥M → Bool)
  let p := fun u : Ω => marginal σ L d M u.1
  have he : ∀ u y, 0 ≤ entry (p u) y := fun u y =>
    div_nonneg (mul_nonneg (by positivity) (marginal_nonneg σ L d M u.1 y)) (by norm_num)
  obtain ⟨hmi,hn⟩ := ShellCut.flipMeasure_cellEntries_mass_eq_one σ L d M i j
  refine le_trans ?_ hn.le
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall ?_) hmi (Filter.Eventually.of_forall ?_)
  · intro u
    dsimp only
    apply mul_nonneg _ (abs_nonneg _)
    unfold cellEntries mass
    exact add_nonneg (add_nonneg (add_nonneg (he _ _) (he _ _)) (he _ _)) (he _ _)
  · intro u
    dsimp only [cellEntries]
    exact weighted_le (he u _) (he u _) (he u _) (he u _)

theorem measured_cover (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M) {R : ℕ} (P : Labels)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (hr : spanAtLeast (block L d K i.val) (block L d K j.val) R) :
    let B := fun S : Finset ↥M => defects d K S
    let Y := cover (longFlag R B) (nearFlag P B)
    let D := ∫ u, rootCost (table σ L d M) i j Y u ∂flipMeasure σ L d M
    let z := √(2*q d)
    let X := partitionZ (grid (ReviewSlide.count L d K)) (truth (largeEvent R)) z
    let Z := partitionZ (grid (ReviewSlide.count L d K)) (truth (allNear P)) z
    pairMean (flipMeasure σ L d M) (fun u => marginal σ L d M u.1) Prod.snd i j ≤ D/2 ∧
      D/2 ≤ 4*(X + Z + X*Z) := by
  intro marks Y D activity X Z
  have hd : 1 ≤ d := le_trans (by decide) (Local.depth_large H.deep)
  let Ω := Gates σ L d × (↥M → Bool)
  let p := fun u : Ω => marginal σ L d M u.1
  let z := fun u : Ω => u.2
  have he : ∀ u y, 0 ≤ entry (p u) y := fun u y =>
    div_nonneg (mul_nonneg (by positivity) (marginal_nonneg σ L d M u.1 y)) (by norm_num)
  let B := fun x : ↥M => block L d K x.1
  have hf : ∀ u, LocalMoments B (table σ L d M u) :=
    fun u => signed_local (local_moments hd H.positive hN M u.1) (z u)
  have hb : ∀ S : Finset ↥M, markedBoundary (grid (ReviewSlide.count L d K))
      (S.image B) (defects d K S) :=
    fun _ _ hx y hy h => mem_filter.mpr ⟨hx,y,(mem_sdiff.mp hy).1,h,(mem_sdiff.mp hy).2⟩
  have hJ := joint hσ H hN i j
  have hq : 0 < q d := exp_pos _
  have hq' := (q_small H).trans (exp_le_one_iff.mpr (by norm_num))
  have hu' := ReviewWhole.union_bound hJ hq.le hq' (Real.sqrt_nonneg (2*q d))
    (Real.sq_sqrt (by positivity : 0 ≤ 2*q d)).symm.le R P
  refine ⟨?_,(div_le_div_of_nonneg_right hu' (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_⟩
  · unfold pairMean cellEntries
    simp_rw [weighted_cov]
    exact ReviewWhole.signed_to_cov (block := B) (fun x => block_in_grid hd H.positive hN x.val)
      hp hu hr hb hf hJ (hw := fun u => four_values (p u) (z u) i j)
      (hpos := fun u => ⟨he u _,he u _,he u _,he u _⟩)
  · change 8 * (X+Z+X*Z) / 2 = _
    ring

theorem measured_pair (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M) {R : ℕ} (P : Labels)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (hs : separate P) (hr : spanAtLeast (block L d K i.val) (block L d K j.val) R) :
    pairMean (flipMeasure σ L d M) (fun u => marginal σ L d M u.1) Prod.snd i j ≤
      32 * factor (q d) (ReviewSlide.count L d K) R P.card := by
  obtain ⟨h₁,h₂⟩ := measured_cover hσ H hN i j P hp hu hr
  exact ReviewWhole.two_terms (exp_pos _) (q_small H) hs (pair_le_one σ d i j) (h₁.trans h₂)

theorem measured_rates (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M) {R : ℕ} (P : Labels)
    (hp : P ⊆ grid (ReviewSlide.count L d K)) (hu : ∀ x : ↥M, block L d K x.val ∉ P)
    (hs : separate P) (hr : spanAtLeast (block L d K i.val) (block L d K j.val) R) :
    let z := √(2*q d)
    let X := partitionZ (grid (ReviewSlide.count L d K)) (truth (largeEvent R)) z
    let Y := partitionZ (grid (ReviewSlide.count L d K)) (truth (allNear P)) z
    let e := pairMean (flipMeasure σ L d M) (fun u => marginal σ L d M u.1) Prod.snd i j
    e ≤ 4*(2*X+Y) ∧ e ≤ 32 * ((ReviewSlide.count L d K:ℝ)^2 * exp (-(R:ℝ)) +
        exp (-beta z * P.card)) := by
  obtain ⟨h₁,h₂⟩ := measured_cover hσ H hN i j P hp hu hr
  exact two_shapes (exp_pos _) (q_small H) hs (pair_le_one σ d i j) (h₁.trans h₂)

/-- Both the spin covariance and the mean change of one bit probability
use the physical conditioning distribution and the same unread blocks. -/
theorem physical_hole (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
    (hN : 1 ≤ ReviewSlide.count L d K)
    (W : Site L → Gate Qubit) (F : Finset (Site L)) (i j : Site L) (P : Labels)
    (hij : i ≠ j) (hi : i ∉ F) (hj : j ∉ F) (hp : P ⊆ grid (ReviewSlide.count L d K))
    (hu : unread (block L d K) (insert i (insert j F)) P) (hs : separate P) :
    let R := blockGap (block L d K i) (block L d K j)
    let A := factor (q d) (ReviewSlide.count L d K) R P.card
    specialCov σ L d W F i j ≤ 32 * A ∧ specialDelta σ L d W F i j ≤ 16 * A := by
  intro R A
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hN
  have hspin : specialCov σ L d W F i j ≤ 32 * A := by
    rw [(specialCov_transfer hσ hL hd W hj i).2,GroupCost.meanResidual_singleton_eq_pairMean hij hi hj]
    let S := insert i (insert j F)
    let a : ↥S := ⟨i,mem_insert_self _ _⟩
    let b : ↥S := ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
    rw [unread_iff] at hu
    exact measured_pair hσ H hN a b P hp (fun x => hu x.val x.property) hs (blockGap_span _ _)
  exact ⟨hspin,by rw [specialCov_eq_delta] at hspin; linarith⟩

theorem hole_rate (H : Width d K) :
    ReviewWhole.beta (√(2 * q d)) = ((d:ℝ)/9216000-log 2) / 24 ∧
    2 ≤ ReviewWhole.beta (√(2 * q d)) := by
  obtain ⟨_,_,hl,_,hb⟩ := small_activity (q := q d) (exp_pos _) (q_small H)
  refine ⟨?_,hb⟩
  have hq : 0 < q d := exp_pos _
  rw [ReviewWhole.beta,abs_of_nonpos (log_nonpos (by positivity) (by linarith)),
    Real.log_sqrt (by positivity),Real.log_mul (by norm_num) hq.ne',q,log_exp]
  ring

end
end Paper.RouteRectangles
