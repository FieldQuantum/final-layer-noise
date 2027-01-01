import Paper.CycleCircuitExposedJoint
import Paper.CycleCircuitHole

/-!
# The unread-block estimate from the article's exposed blocks
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Exposed
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}


theorem local_moments (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (M : Finset (Site L)) (U : Gates standard L d) :
    LocalMoments (fun x : ↥M => blockOf L d x.1) (walsh (marginalDist L d M U)) := by
  intro A B hdisj
  rw [walsh_marginalDist,walsh_marginalDist,walsh_marginalDist,image_union]
  refine circuit_block_localMoments hd hN U (A.image Subtype.val) (B.image Subtype.val) ?_
  intro x hx y hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  exact hdisj x hx' y hy'

theorem pair (hd : threshold ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (M : Finset (Site L)) (i j : ↥M) (P : Labels) (R : ℕ)
    (hP : P ⊆ grid (N_of_Ld L d)) (hu : ∀ x : ↥M, blockOf L d x.1 ∉ P)
    (hs : separate P) (hr : spanAtLeast (blockOf L d i.1) (blockOf L d j.1) R) :
    pairMean (circuitFlipMeasure L d M) (fun u => marginalDist L d M u.1) Prod.snd i j ≤
      16 * exp 1 * ((N_of_Ld L d:ℝ)^2 * exp (-(1:ℝ)*R) + exp (-(1:ℝ)*P.card)) := by
  let Ω := Gates standard L d × (↥M → Bool)
  let p := fun u : Ω => marginalDist L d M u.1
  let z := fun u : Ω => u.2
  let ν := circuitFlipMeasure L d M
  let block := fun x : ↥M => blockOf L d x.1
  have hd₁ : 1 ≤ d := le_trans (by decide) (depth_large hd)
  have hinside : ∀ x, block x ∈ grid (N_of_Ld L d) := fun x => blockOf_in_grid hd₁ hN x.1
  have hmark : ∀ S, markedBoundary (grid (N_of_Ld L d)) (S.image block) (defects d S) :=
    fun _ _ hx y hy h => mem_filter.mpr ⟨hx,y,(mem_sdiff.mp hy).1,h,(mem_sdiff.mp hy).2⟩
  have he : ∀ u y, 0 ≤ entry (p u) y := fun u y =>
    div_nonneg (mul_nonneg (by positivity) (marginalDist_nonneg L d M u.1 y)) (by norm_num)
  obtain ⟨hmi,hn⟩ := circuitFlip_cellEntries_mass_eq_one L d M i j
  have hpair : pairMean ν p z i j ≤ 1 := by
    apply le_trans _ hn.le
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall ?_) hmi (Filter.Eventually.of_forall ?_)
    · intro u
      dsimp only
      apply mul_nonneg _ (abs_nonneg _)
      unfold cellEntries mass
      exact add_nonneg (add_nonneg (add_nonneg (he _ _) (he _ _)) (he _ _)) (he _ _)
    · intro u
      dsimp only [cellEntries]
      exact weighted_le (he u _) (he u _) (he u _) (he u _)

  have hf : ∀ u, LocalMoments block (circuitSignedWalsh L d M u) :=
    fun u => signed_local (local_moments hd₁ hN M u.1) (z u)
  have hq : 0 ≤ q d := (exp_pos _).le
  rcases hs with hs | hs
  · have h : BlockLayout block (N_of_Ld L d) R P (defects d) i j :=
      ⟨hinside,hP,hu,fun a ha b hb e => Classical.byContradiction fun h => hs a ha b hb h e,hr,hmark⟩
    apply FinalLayer.pair_of_joint h hf hq (q_small hd) (joint hd hN i j)
      (hw := fun u => four_values (p u) (z u) i j)
      (hp := fun u => ⟨he u _,he u _,he u _,he u _⟩) hpair
    unfold pairMean cellEntries
    simp_rw [weighted_cov]
    rfl
  · have h : ColumnPair.ColumnLayout block (N_of_Ld L d) R P (defects d) i j :=
      ⟨hinside,hP,hu,fun a ha b hb e => Classical.byContradiction fun h => hs a ha b hb h e,hr,hmark⟩
    apply ColumnPair.pair_of_joint h hf hq (q_small hd) (joint hd hN i j)
      (hw := fun u => four_values (p u) (z u) i j)
      (hp := fun u => ⟨he u _,he u _,he u _,he u _⟩) hpair
    unfold pairMean cellEntries
    simp_rw [weighted_cov]
    rfl

theorem special_hole (hd : threshold ≤ d) (W : Site L → Gate Qubit)
    (F : Finset (Site L)) (i j : Site L) (P : Labels) :
    i ≠ j → i ∉ F → j ∉ F → P ⊆ grid (coarseCount L d) →
    unread (coarseBlock L d) (insert i (insert j F)) P → separate P →
    let R := blockGap (coarseBlock L d i) (coarseBlock L d j)
    let H := holeFactor (coarseCount L d) R P.card
    specialCov standard L d W F i j ≤ 16 * H ∧
    specialDelta standard L d W F i j ≤ 8 * H := by
  intro hij hi hj hp hu hs R H
  have hd₁ := depth_large hd
  have hL := size_of_endpoints hij
  have hd4 : 4 ≤ d := by omega
  have hspin : specialCov standard L d W F i j ≤ 16 * H := by
    by_cases hN : 2 ≤ N_of_Ld L d
    · have hN₁ : 1 ≤ N_of_Ld L d := by omega
      rw [(specialCov_transfer standard_cyclic hL hd4 W hj i).2,
        standard_meanResidual, SlidingCost.meanResidual_singleton_eq_pairMean hij hi hj]
      let S := insert i (insert j F)
      let a : ↥S := ⟨i,mem_insert_self _ _⟩
      let b : ↥S := ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [unread_iff] at hu
      simp only [H, R, holeFactor, coarseBlock, if_pos hN, coarseCount,
        max_eq_right hN₁] at hu hp ⊢
      have hpun : ∀ x : ↥S, blockOf L d x.val ∉ P := fun x => hu x.val x.property
      have hspan := blockGap_span (blockOf L d a.val) (blockOf L d b.val)
      simpa only [neg_one_mul,mul_assoc] using pair hd hN₁ S a b P _ hp hpun hs hspan
    · refine (specialCov_le_one standard_cyclic hL hd4 W hj i).trans ?_
      have hN₁ : N_of_Ld L d ≤ 1 := by omega
      simp only [H, R, holeFactor, coarseCount, max_eq_left hN₁, coarseBlock,
        if_neg hN, blockGap, natDist, Nat.sub_self, Nat.add_zero, max_self,
        Nat.cast_zero, Nat.cast_one, neg_zero, exp_zero, one_pow, one_mul]
      have h1 : 1 ≤ exp 1 := one_le_exp_iff.mpr (by norm_num)
      have h2 : 1 ≤ 1 + exp (-(P.card:ℝ)) := le_add_of_nonneg_right (exp_pos _).le
      exact one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_mul_of_one_le_of_one_le h1 h2)
  exact ⟨hspin, by rw [specialCov_eq_delta] at hspin; linarith⟩

end
end Paper.CycleCircuit.Exposed
