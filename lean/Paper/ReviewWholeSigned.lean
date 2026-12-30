import Paper.ReviewWholeCover
import Paper.CycleCircuitWalshSigns

/-! # SM S3, the signed union and the mixed term for distance witnesses -/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset MeasureTheory Real FinalLayer
open Paper.CycleCircuit (separate)
noncomputable section

variable {I Ω : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
variable {n R : ℕ} {P : Finset Point} {block : I → Point}
  {B : Finset I → Finset Point} {i j : I}

def longFlag (R : ℕ) (B : Finset I → Finset Point) (S : Finset I) :=
  truth (largeEvent R) (B S)

def nearFlag (P : Finset Point) (B : Finset I → Finset Point) (S : Finset I) :=
  truth (allNear P) (B S)

/-- The signed determinant is unchanged by the exact union.
This equality holds before either the absolute value or the average. -/
theorem signed_identity (hin : ∀ x, block x ∈ grid n) (hp : P ⊆ grid n)
    (hu : ∀ x, block x ∉ P) (hr : spanAtLeast (block i) (block j) R)
    (hb : ∀ S, markedBoundary (grid n) (S.image block) (B S))
    {m : Finset I → ℝ} (hm : LocalMoments block m) :
    signedSum m i j (cover (longFlag R B) (nearFlag P B)) =
      signedSum m i j (fun _ => 1) := by
  refine Paper.CycleCircuit.WalshCost.exchange m i j (cover (longFlag R B) (nearFlag P B)) hm ?_
  intro V hi hj hl
  have hg : V.image block ⊆ grid n := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact hin x
  have h : P ⊆ grid n \ V.image block := by
    intro y hy
    refine mem_sdiff.mpr ⟨hp hy,?_⟩
    intro hf
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    exact hu x hy
  unfold cover longFlag nearFlag
  rcases planar hi hj hg hl hr h (hb V) with ht | ht <;> rw [(truth_iff _ _).mpr ht] <;> ring

theorem scaled_cost (ν : Measure Ω) (m : Ω → Finset I → ℝ) (i j : I)
    (a : ℝ) (f : Finset I → ℝ) :
    (∫ u, rootCost m i j (fun S => a*f S) u ∂ν) =
      √|a| * (∫ u, rootCost m i j f u ∂ν) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [rootCost,signedSum,mul_assoc,← mul_sum,abs_mul,Real.sqrt_mul (abs_nonneg a)]

variable {ν : Measure Ω} {m : Ω → Finset I → ℝ} {q z : ℝ}

theorem union_bound (H : Joint ν m i j (grid n) B q)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hz : 0 ≤ z) (hz' : 2*q ≤ z^2)
    (R : ℕ) (P : Finset Point) :
    let G := longFlag R B
    let F := nearFlag P B
    let X := partitionZ (grid n) (truth (largeEvent R)) z
    let Y := partitionZ (grid n) (truth (allNear P)) z
    (∫ u, rootCost m i j (cover G F) u ∂ν) ≤ 8 * (X + Y + X*Y) := by
  intro G F X Y
  let K := fun S => G S * F S
  have hG : (∫ u, rootCost m i j G u ∂ν) ≤ 8 * X :=
    boolean_cost H hq hq' hz hz' (truth (largeEvent R)) (truth_bound _)
  have hF : (∫ u, rootCost m i j F u ∂ν) ≤ 8 * Y :=
    boolean_cost H hq hq' hz hz' (truth (allNear P)) (truth_bound _)
  have hK : (∫ u, rootCost m i j K u ∂ν) ≤ 8 * X * Y :=
    overlap_cost H hq hq' hz hz' (truth (largeEvent R)) (truth (allNear P)) (truth_bound _) (truth_bound _)
  have hh : Integrable (fun u => rootCost m i j G u + rootCost m i j F u) ν :=
    (H.integrable G).add (H.integrable F)
  refine (integral_mono (H.integrable (cover G F)) (hh.add (H.integrable K)) (fun u => ?_)).trans ?_
  · simp only [rootCost,signed_cover,Pi.add_apply]
    exact root_cover _ _ _
  · simp only [Pi.add_apply]
    rw [integral_add hh (H.integrable K), integral_add (H.integrable G) (H.integrable F)]
    linarith only [hG,hF,hK]

theorem signed_to_cov (hin : ∀ x, block x ∈ grid n) (hp : P ⊆ grid n)
    (hu : ∀ x, block x ∉ P) (hr : spanAtLeast (block i) (block j) R)
    (hb : ∀ S, markedBoundary (grid n) (S.image block) (B S))
    (hm : ∀ u, LocalMoments block (m u)) (H : Joint ν m i j (grid n) B q)
    {a b c d : Ω → ℝ} (hpos : ∀ u, 0 ≤ a u ∧ 0 ≤ b u ∧ 0 ≤ c u ∧ 0 ≤ d u)
    (hw : ∀ u, (∑ S, m u S) = 4*a u ∧ (∑ S, m u S * walshSign j S) = 4*b u ∧
      (∑ S, m u S * walshSign i S) = 4*c u ∧
      (∑ S, m u S * walshSign i S * walshSign j S) = 4*d u) :
    (∫ u, 4 * |det4 (a u) (b u) (c u) (d u)| / mass (a u) (b u) (c u) (d u) ∂ν) ≤
      (∫ u, rootCost m i j (cover (longFlag R B) (nearFlag P B)) u ∂ν) / 2 := by
  rw [← integral_div]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_)
    ((H.integrable _).div_const _) (Filter.Eventually.of_forall fun u => ?_)
  · obtain ⟨ha,hb',hc,hd⟩ := hpos u
    unfold mass
    positivity
  · obtain ⟨ha,hb',hc,hd⟩ := hpos u
    obtain ⟨wa,wb,wc,wd⟩ := hw u
    have he : signedSum (m u) i j (cover (longFlag R B) (nearFlag P B)) =
        16*det4 (a u) (b u) (c u) (d u) := by
      rw [signed_identity hin hp hu hr hb (hm u),walsh_determinant,wa,wb,wc,wd]
      unfold det4
      ring
    simp only [rootCost,he]
    exact remove_denominator ha hb' hc hd

end
end Paper.ReviewWhole
