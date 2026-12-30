import Paper.RouteS11NumbersTable
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The normalized schedule inequality in SM 3214

Use the unrounded last pressure and the actual number of extra pairs.
Multiplication by the discount is monotone in the prefix bound even
when the actual prefix is below the last pressure.
-/

set_option autoImplicit false

namespace Paper.DepthProof.ExactSchedule
open Real Paper.DepthNumbers Paper.DepthCount.Walk
noncomputable section

theorem envelope_antitone {τ : ℕ} (hτ : Admissible τ) :
    AntitoneOn (fun x : ℝ => 1/10 + (x^(a₁ τ)-1/10)*x^(-(a₂ τ))) (Set.Ici 1) := by
  let f := fun x : ℝ => 1/10 + (x^(a₁ τ)-1/10)*x^(-(a₂ τ))
  have hd : DifferentiableOn ℝ f (Set.Ici 1) := by
    intro x hx
    have hn : x ≠ 0 := (zero_lt_one.trans_le (Set.mem_Ici.mp hx)).ne'
    exact ((((differentiableAt_rpow_const_of_ne (a₁ τ) hn).sub_const (1/10)).mul
      (differentiableAt_rpow_const_of_ne (-(a₂ τ)) hn)).const_add (1/10)).differentiableWithinAt
  exact antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuousOn
    (hd.mono interior_subset) (fun x hx => (scheduled_envelope hτ).2 x (interior_subset hx))

private theorem normalized_le {Q Y y r A R : ℝ} (hY : 0 < Y) (hq : 10*Q < Y)
    (hA : 1 ≤ A) (hy : y ≤ A*Y) (hr : 0 ≤ r) (hR : r ≤ R) (hr' : R ≤ 1) :
    (Q+(y-Q)*r)/Y ≤ 1/10 + (A-1/10)*R := by
  have hpos : 0 ≤ A*Y-Q := by linarith only [hY,hq,le_mul_of_one_le_left hY.le hA]
  rw [div_le_iff₀ hY]
  linarith only [mul_le_mul_of_nonneg_right hy hr,
    mul_le_mul_of_nonneg_left hR hpos, mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hr')]

/-- Both inequalities in the normalized envelope, without any rational
substitution for Y or Q. -/
theorem normalized_envelope {x : ℝ} {τ m : ℕ} (hx : 1 ≤ x) (hτ : Admissible τ)
    (hm : (τ:ℝ)*(x-1) ≤ 2*(m:ℝ)) :
    let f := fun u : ℝ => 1/10 + (u^(a₁ τ)-1/10)*u^(-(a₂ τ))
    step x (lastCode τ) m (value x τ) / value 1 τ ≤ f x ∧ f x ≤ 1 := by
  intro f
  have hx' := zero_lt_one.trans_le hx
  have hY : 0 < value 1 τ := by
    rcases hτ with rfl | ⟨b,rfl⟩
    · exact lt_trans (by norm_num) analytic_empty.1
    exact lt_trans (by norm_num) (value_gt b)
  have ht : 0 < (lastTheta τ:ℝ) := by linarith [(last_theta_range τ).1]
  have hk := kappa_pos
  have ha : 0 ≤ a₁ τ := by unfold a₁; positivity
  have hb : 0 ≤ a₂ τ := by unfold a₂; positivity
  have ht' : theta (lastCode τ) = (lastTheta τ:ℝ) := by
    rw [← (last_code τ).2]
    unfold theta
    push_cast
    rfl
  have hp := shifted_prefix hx hτ
  rw [mul_comm (a₁ τ) _,← rpow_def_of_pos hx'] at hp
  obtain ⟨hr,hR⟩ := extra_pair_bound hx τ m hm
  have hf : f 1 = 1 := (scheduled_envelope hτ).1
  refine ⟨?_, ((envelope_antitone hτ) (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr hx) hx).trans_eq hf⟩
  rw [step,ht']
  exact normalized_le hY (pressure_small hτ) (one_le_rpow hx ha) hp
    (pow_nonneg (pairRatio_pos (add_pos_of_pos_of_nonneg ht (shift_nonneg hx))).le m)
    (hr.trans hR) (rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hb))

/-- The ceiling on the output length supplies exactly this many extra pairs. -/
theorem depth_envelope {d τ : ℕ} (hd : 550 ≤ d) (hτ : Admissible τ) :
    let x := scale d
    let m := (outputLayers d τ - τ)/2
    let u := 1/10 + (x^(a₁ τ)-1/10)*x^(-(a₂ τ))
    outputLayers d τ = τ + 2*m ∧
      step x (lastCode τ) m (value x τ) / value 1 τ ≤ u ∧ u ≤ 1 := by
  obtain ⟨m,hn,hm⟩ := extra_pairs hd hτ
  have ht := hτ.range
  have hi := (split_valid hd hτ).2.2.1
  dsimp only
  rw [show (outputLayers d τ - τ)/2 = m by omega]
  exact ⟨by omega,normalized_envelope (scale_ge hd) hτ hm⟩

end
end Paper.DepthProof.ExactSchedule
