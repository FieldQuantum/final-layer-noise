import Paper.NewLocal

/-!
# SM S3, full chain of joint projection and history costs (1028–1032, 1085–1090)

The logarithm in the intermediate bound is taken only of the
unconstrained midpoint mass, which is positive. A restricted mass may
vanish. All rectangles use the same physical gate draw.
-/
set_option autoImplicit false
namespace Paper.NewLocal
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.CycleCircuit Paper.SpecialUnitary
open Paper.CoarseGrid Paper.ReviewSlide
open Paper.CycleCircuit.Local (threshold log_lower log_large)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d r : ℕ}

def intermediate (σ : ℕ → Fin 4) (B : Box L d (K_of_d d)) : ℝ :=
  exp (((B.scheduledJ σ).card:ℝ) / 2 * log 2 +
    log (B.scheduledMidpoint σ (B.scheduledSupport σ)) / 2 -
    (1/2304:ℝ) * d * B.k / 2 * log (5/4))

/-- The exact first factor counts the square root of the idle patterns.
The exponent in the middle uses the eight-charge history estimate. -/
theorem amplitude (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (B : Box L d (K_of_d d)) :
    B.scheduledAmplitude σ = (2:ℝ)^(((B.scheduledJ σ).card:ℝ)/2) * √(weight σ B) ∧
    B.scheduledAmplitude σ ≤ intermediate σ B ∧ intermediate σ B ≤ boxCost B := by
  have h := regime_of_box hd B
  let J := (B.scheduledJ σ).card
  let Z := B.scheduledMidpoint σ (B.scheduledSupport σ)
  obtain ⟨hz,ha,hb⟩ := midpoint hσ hd B
  have hz' : 0 < Z := hz
  have hmid : log Z ≤ 280000*(1+B.b*d*log (d:ℝ)) := ha.trans hb
  refine ⟨?_, ?_, ?_⟩
  · have hs : √((2:ℝ)^J) = (2:ℝ)^((J:ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      ring
    unfold Box.scheduledAmplitude weight
    rw [B.restricted_without_idle σ h]
    exact congrArg (· * _) hs
  · have hw := ArxivLocalInterface.constrained_mass B hσ h _ (B.scheduledSupport_sub σ)
      (Or.inl rfl)
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [ReviewSlideCyclic.amplitude_sq]
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (2:ℝ)^J)).trans ?_
    have hpow : (2:ℝ)^J = exp ((J:ℝ)*log 2) := by
      rw [exp_nat_mul,exp_log (by norm_num)]
    change _ * (Z * _) ≤ exp ((J:ℝ) / 2 * log 2 + log Z / 2 -
      (1/2304:ℝ) * d * B.k / 2 * log (5/4)) ^ 2
    rw [hpow, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4/5),
      show (4:ℝ)/5 = (5/4)⁻¹ by norm_num, log_inv, ← exp_log hz',
      ← exp_add, ← exp_add, sq, ← exp_add, exp_le_exp, log_exp]
    exact le_of_eq (by ring)
  · have hi : J ≤ 1060 * B.b * d := B.scheduledJ_le hσ h
    have hj : (J:ℝ)*log 2 ≤ 1060*B.b*d :=
      (mul_le_of_le_one_right (by positivity)
        (show log 2 ≤ 1 from by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans
        (by exact_mod_cast hi)
    have hl : 1 ≤ log (d:ℝ) := by linarith only [log_large hd]
    have hbd := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (B.b:ℝ)*d)
    have hk := mul_le_mul_of_nonneg_right log_lower (by positivity : 0 ≤ (d:ℝ)*B.k)
    rw [intermediate, boxCost, exp_le_exp]
    change (J:ℝ) / 2 * log 2 + log Z / 2 - _ ≤ _
    linarith only [hmid, hj, hbd, hk, show 0 ≤ (B.b:ℝ)*d by positivity]

/-- At the fourth-root scale the product bound has no width, area or
number-of-rectangles premise beyond the given family of separated boxes.
It includes the empty family. -/
theorem product (hσ : DepthGeometry.Cyclic σ) (hd : threshold ≤ d)
    (B : Fin r → Box L d (K_of_d d))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ (B i).sites, ∀ y ∈ (B j).sites, 2*d < gridDist x y)
    (M : Finset (Site L)) (R : Site L → Gate Qubit) :
    let μ := productHaar (Index σ L d)
    let f := fun U => familyL1 B M (measurement σ L d R U)
    let Y := ∏ i, (2:ℝ)^((((B i).scheduledJ σ).card:ℝ)/2) * √(weight σ (B i))
    Integrable f μ ∧ (∫ U, f U ∂μ) ≤ Y ∧
    Y ≤ ∏ i, intermediate σ (B i) ∧
    (∏ i, intermediate σ (B i)) ≤ ∏ i,
      exp (250000 * (1 + ((B i).b:ℝ) * d * log d) - (1/23040:ℝ) * d * (B i).k) := by
  obtain ⟨hi,he,_⟩ := ReviewSlideCyclic.fourth_root_all_sizes hσ hd B hsep M R
  intro μ f Y
  have hY : Y = ∏ i, (B i).scheduledAmplitude σ :=
    prod_congr rfl fun i _ => (amplitude hσ hd (B i)).1.symm
  rw [hY]
  exact ⟨hi,he, prod_le_prod (fun i _ => ReviewSlideCyclic.amplitude_nonneg (B i) σ)
    (fun i _ => (amplitude hσ hd (B i)).2.1),
    prod_le_prod (fun _ _ => (exp_pos _).le) (fun i _ => (amplitude hσ hd (B i)).2.2)⟩

end
end Paper.NewLocal
