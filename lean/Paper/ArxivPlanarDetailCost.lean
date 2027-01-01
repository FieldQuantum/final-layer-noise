import Paper.ArxivPlanarDetailSigned
import Paper.ArxivDefect

/-!
# SM S3, lines 1375–1394. Termwise bounds under the physical gate law

The exponent k counts labels in the coefficient estimate. The joint
estimate charges only the union W of the imposed labels. The inequality
k ≤ 2 |W| includes complete overlap and is sufficient in both cases.
-/

set_option autoImplicit false
namespace Paper.ArxivPlanar
open Finset Real FinalLayer Paper.Circuit Paper.CoarseGrid
open Paper.ReviewWhole.Variable (Width)
open Paper.RouteRectangles (Lcost Lcost_eq)
open Paper.ArxivJoint (q prescribed physical_joint physical_sum)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ} {M : Finset (Site L)}
variable (hσ : DepthGeometry.Cyclic σ) (H : Width d K)
  (he : 9*(K:ℝ)^2*log 8 ≤ (1/46080:ℝ)*d/100) (hn : 1 ≤ ReviewSlide.count L d K)
  (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j)

include hσ H he hn hij

theorem scaled_prescription (W : Labels) {a : ℝ} {k : ℕ} (ha : |a| ≤ 2^k)
    (hk : k ≤ W.card + W.card) :
    let C := Lcost σ d R M i j
    let z := √(2*q d)
    C (a • prescribed d K W) = √|a| * C (prescribed d K W) ∧
    C (a • prescribed d K W) ≤ 8 * √((2:ℝ)^k) * (q d)^W.card ∧
    8 * √((2:ℝ)^k) * (q d)^W.card ≤ 8 * z^k := by
  intro C z
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hn
  have hs : C (a • prescribed d K W) = √|a| * C (prescribed d K W) := by
    unfold C
    rw [(Lcost_eq hσ hL hd R i j _).2,(Lcost_eq hσ hL hd R i j _).2,
      CycleCircuit.WalshCost.homogeneity]
  obtain ⟨hp,hu,_⟩ := ArxivDefect.activity H.deep
  refine ⟨hs,?_,?_⟩
  · rw [hs]
    calc
      _ ≤ √|a| * (8 * (q d)^W.card) :=
        mul_le_mul_of_nonneg_left (physical_joint hσ H he hn R hij W) (sqrt_nonneg _)
      _ ≤ √((2:ℝ)^k) * (8 * (q d)^W.card) :=
        mul_le_mul_of_nonneg_right (sqrt_le_sqrt ha) (by positivity)
      _ = _ := by ring
  · have h := monomial_cost (a := (2:ℝ)^k) (by rw [abs_of_nonneg (by positivity)]) hk
      hp.le (hu.trans (exp_le_one_iff.mpr (by norm_num))) (sqrt_nonneg (2*q d))
      (Real.sq_sqrt (by positivity : 0 ≤ 2*q d)).symm.le
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^k)] at h
    exact (show _ = √((2:ℝ)^k) * (8 * (q d)^W.card) by ring).trans_le h

/-- Apply to either `largeEvent r` or `ReviewWhole.allNear P`. -/
theorem event_cost (J : Labels → Prop) :
    let V := grid (ReviewSlide.count L d K)
    let C := Lcost σ d R M i j
    let T := ∑ A ∈ family V (truth J), C (mob (truth J) A • prescribed d K A)
    C (eventWeight d K (truth J)) ≤ T ∧ T ≤ 8 * partitionZ V (truth J) (√(2*q d)) := by
  intro V C T
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hn
  refine ⟨physical_sum hσ hL hd R i j _ _ _ (event_expansion d K (truth J)),?_⟩
  rw [partitionZ,mul_sum]
  refine sum_le_sum fun A _ => ?_
  obtain ⟨_,h₁,h₂⟩ := scaled_prescription hσ H he hn R hij A
    (mob_bound (truth J) (truth_bound J) A) (Nat.le_add_right _ _)
  exact h₁.trans h₂

/-- The product bound uses a double sum over coefficients. Both
copies use one circuit law throughout the estimate. -/
theorem event_product_cost (E F : Labels → Prop) :
    let V := grid (ReviewSlide.count L d K)
    let G := truth E
    let J := truth F
    let C := Lcost σ d R M i j
    let z := √(2*q d)
    let T := ∑ t ∈ family V G ×ˢ family V J,
      C ((mob G t.1 * mob J t.2) • prescribed d K (t.1 ∪ t.2))
    let Z := ∑ t ∈ family V G ×ˢ family V J, 8 * z^t.1.card * z^t.2.card
    C (fun p => eventWeight d K G p * eventWeight d K J p) ≤ T ∧
      T ≤ Z ∧ Z = 8 * partitionZ V G z * partitionZ V J z := by
  intro V G J C z T Z
  obtain ⟨hL,hd⟩ := ReviewWhole.Variable.size H hn
  refine ⟨physical_sum hσ hL hd R i j _ _ _ (overlap_expansion d K G J),?_,?_⟩
  · refine sum_le_sum fun ⟨A,B⟩ _ => ?_
    have ha : |mob G A * mob J B| ≤ 2^(A.card+B.card) := by
      rw [abs_mul,pow_add]
      exact mul_le_mul (mob_bound G (truth_bound E) A) (mob_bound J (truth_bound F) B)
        (abs_nonneg _) (by positivity)
    have hk : A.card+B.card ≤ (A ∪ B).card + (A ∪ B).card :=
      Nat.add_le_add (card_le_card subset_union_left) (card_le_card subset_union_right)
    obtain ⟨_,h₁,h₂⟩ := scaled_prescription hσ H he hn R hij (A ∪ B) ha hk
    have ht := h₁.trans h₂
    rw [pow_add,← mul_assoc] at ht
    exact ht
  · unfold Z partitionZ
    conv_rhs => lhs; rw [mul_sum]
    rw [sum_product,sum_mul]
    simp_rw [mul_sum]

end
end Paper.ArxivPlanar
