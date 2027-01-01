import Paper.ReviewWholeSigned
import Paper.CycleCircuitExposedPair

/-! # SM S3, the two-point formula with the printed activity and decay rates -/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CircuitDisintegration Paper.CoarseGrid
open Paper.CycleCircuit
noncomputable section

def factor (q : ℝ) (n R k : ℕ) : ℝ :=
  (n:ℝ)^2 * exp (-log 2 * R) + exp (-beta (√(2*q)) * k)

theorem distance_eq (R : ℕ) : exp (-log 2 * R) = (1/2:ℝ)^R := by
  rw [mul_comm, exp_nat_mul, exp_neg, exp_log (by norm_num : (0:ℝ) < 2),one_div]

theorem two_terms {n R : ℕ} {P : Finset Point} {q e : ℝ}
    (hq : 0 < q) (hq' : q ≤ exp (-49)) (hs : separate P) (he : e ≤ 1)
    (hc : let X := partitionZ (grid n) (truth (largeEvent R)) (√(2*q))
          let Y := partitionZ (grid n) (truth (allNear P)) (√(2*q))
          e ≤ 4 * (X + Y + X*Y)) :
    e ≤ 32 * factor q n R P.card := by
  let z := √(2*q)
  let X := partitionZ (grid n) (truth (largeEvent R)) z
  let Y := partitionZ (grid n) (truth (allNear P)) z
  have hX : 0 ≤ X := sum_nonneg fun _ _ => by positivity
  have hx : 0 ≤ (n:ℝ)^2 * (1/2:ℝ)^R := by positivity
  obtain ⟨hz,_,hl,ht,hb⟩ := small_activity hq hq'
  have hY : Y ≤ exp (-beta z * P.card) := near_bound (grid n) hs hz (by linarith) ht hb
  have hu := hY.trans (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by change -beta (√(2*q)) ≤ 0; linarith) (by positivity)))
  rw [factor,distance_eq]
  change e ≤ 32 * ((n:ℝ)^2 * (1/2:ℝ)^R + exp (-beta z * P.card))
  by_cases h : 2*(n:ℝ)^2 * (1/2:ℝ)^R ≤ 1
  · have h₁ : X ≤ 4*(n:ℝ)^2 * (1/2:ℝ)^R := large_bound hz.le hl h
    change e ≤ 4 * (X + Y + X*Y) at hc
    linarith only [hc,hY,mul_le_of_le_one_right hX hu,h₁,exp_pos (-beta z * P.card)]
  linarith only [he,h,exp_pos (-beta z * P.card)]

variable {I Ω : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
variable {n R : ℕ} {P : Finset Point} {block : I → Point}
  {B : Finset I → Finset Point} {i j : I}
  {ν : Measure Ω} {m : Ω → Finset I → ℝ} {q : ℝ}

theorem pair_of_joint (hin : ∀ x, block x ∈ grid n) (hp : P ⊆ grid n)
    (hu : ∀ x, block x ∉ P) (hs : separate P)
    (hr : spanAtLeast (block i) (block j) R)
    (hb : ∀ S, markedBoundary (grid n) (S.image block) (B S))
    (hm : ∀ u, LocalMoments block (m u)) (H : Joint ν m i j (grid n) B q)
    (hq : 0 < q) (hq' : q ≤ exp (-49))
    {a b c d : Ω → ℝ} (hpos : ∀ u, 0 ≤ a u ∧ 0 ≤ b u ∧ 0 ≤ c u ∧ 0 ≤ d u)
    (hw : ∀ u, (∑ S, m u S) = 4*a u ∧ (∑ S, m u S * walshSign j S) = 4*b u ∧
      (∑ S, m u S * walshSign i S) = 4*c u ∧
      (∑ S, m u S * walshSign i S * walshSign j S) = 4*d u)
    {e : ℝ} (he : e ≤ 1)
    (hd : e = ∫ u, 4 * |det4 (a u) (b u) (c u) (d u)| /
      mass (a u) (b u) (c u) (d u) ∂ν) :
    e ≤ 32 * factor q n R P.card := by
  refine two_terms hq hq' hs he ?_
  rw [hd]
  refine (signed_to_cov hin hp hu hr hb hm H hpos hw).trans ?_
  have h₁ := hq'.trans (exp_le_one_iff.mpr (by norm_num))
  have h₂ := union_bound H hq.le h₁ (Real.sqrt_nonneg (2*q))
    (Real.sq_sqrt (by positivity : 0 ≤ 2*q)).symm.le R P
  exact (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

variable {L d : ℕ} {M : Finset (Site L)}

theorem measured_pair {block : ↥M → Point} {B : Finset ↥M → Finset Point} {i j : ↥M}
    (hin : ∀ x, block x ∈ grid n) (hp : P ⊆ grid n)
    (hu : ∀ x, block x ∉ P) (hs : separate P)
    (hr : spanAtLeast (block i) (block j) R)
    (hb : ∀ S, markedBoundary (grid n) (S.image block) (B S))
    (hm : ∀ U, LocalMoments block (walsh (marginalDist L d M U)))
    (H : Joint (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j (grid n) B q)
    (hq : 0 < q) (hq' : q ≤ exp (-49)) :
    pairMean (circuitFlipMeasure L d M) (fun u => marginalDist L d M u.1) Prod.snd i j ≤
      32 * factor q n R P.card := by
  let Ω := Gates standard L d × (↥M → Bool)
  let p := fun u : Ω => marginalDist L d M u.1
  let z := fun u : Ω => u.2
  let ν := circuitFlipMeasure L d M
  have he : ∀ u y, 0 ≤ entry (p u) y := fun u y =>
    div_nonneg (mul_nonneg (by positivity) (marginalDist_nonneg L d M u.1 y)) (by norm_num)
  obtain ⟨hmi,hn⟩ := circuitFlip_cellEntries_mass_eq_one L d M i j
  have hpair : pairMean ν p z i j ≤ 1 := by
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
  have hf : ∀ u, LocalMoments block (circuitSignedWalsh L d M u) :=
    fun u => signed_local (hm u.1) (z u)
  apply pair_of_joint hin hp hu hs hr hb hf H hq hq'
    (hw := fun u => four_values (p u) (z u) i j)
    (hpos := fun u => ⟨he u _,he u _,he u _,he u _⟩) hpair
  unfold pairMean cellEntries
  simp_rw [weighted_cov]
  rfl

end
end Paper.ReviewWhole
