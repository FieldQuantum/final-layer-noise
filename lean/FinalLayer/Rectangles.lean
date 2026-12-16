import FinalLayer.Backward

/-! Recombine the two copies on a joint input. Only the relaxed swap
weights factor by region. Pauli evaluations may depend jointly on all
rectangles and the idle-wire record. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

/-- The second moment after projection. Here c and v refer to the
restricted coefficients and evaluations. The per-rectangle transfers
bound the total weight over all allowed swaps and idle records. -/
inductive ProjectedMoment (r : ℕ) (loss : ℝ) : ℝ → Prop
  | expansion {D P H : Type} [Fintype D] [Fintype P] [Fintype H]
      (c v : D → P → ℝ) (w : H → ℝ) (Q : H → P → ℝ) (R : Finset H)
      (hc : ∀ d p, 0 ≤ c d p) (hv : ∀ d p, 0 ≤ v d p) (hw : ∀ h, 0 ≤ w h)
      (hq : ∀ h p, 0 ≤ Q h p)
      (dom : ∀ d p, c d p ≤ ∑ h, w h * Q h p)
      (support : ∀ d p, 0 < c d p → ∀ h, 0 < Q h p → h ∈ R)
      (swap : ∀ d, ∀ h ∈ R, ∑ p, Q h p * v d p ≤ 1)
      (M : Fin r → ℝ) (hm : ∀ i, 0 ≤ M i) (data : ∀ i, RectangleData (M i) loss)
      (factor : (Fintype.card D:ℝ) * (∑ h ∈ R, w h) ≤ ∏ i, M i) :
      ProjectedMoment r loss (∑ d, ∑ p, c d p * v d p)

theorem projected_decay {r : ℕ} {loss X : ℝ} (h : ProjectedMoment r loss X) :
    X ≤ exp (-2*loss*r) := by
  cases h with
  | expansion c v w Q R hc hv hw hq dom support swap M hm data factor =>
    have h₀ := sum_le_sum (s := univ) (fun d _ =>
      marked_comparison (c d) (v d) w Q R (hc d) (hv d) hw hq (dom d) (support d) (swap d))
    rw [sum_const, card_univ,nsmul_eq_mul] at h₀
    apply (h₀.trans factor).trans
    have h₁ := prod_le_prod (s := univ) (fun i _ => hm i)
      (fun i _ => rectangle_decay (data i))
    rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,mul_comm (r:ℝ)] at h₁
    exact h₁

/-- Jensen with no division by the norm. A can include the random
circuit, the exterior conditioning record and the sampled signs. -/
theorem first_from_second {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} (hf : Integrable f μ)
    (hs : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, |f x| ∂μ)^2 ≤ ∫ x, f x^2 ∂μ := by
  let m := ∫ x, |f x| ∂μ
  have h₀ : Integrable (fun x => (f x)^2 - (2*m)*|f x|) μ :=
    hs.sub (hf.abs.const_mul (2*m))
  have hh : 0 ≤ ∫ x, (f x)^2 - (2*m)*|f x| + m^2 ∂μ := by
    apply integral_nonneg
    intro x
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg (|f x|-m),sq_abs (f x)]
  rw [integral_add h₀ (integrable_const _),integral_sub hs (hf.abs.const_mul _),
    integral_const_mul,integral_const,show μ.real Set.univ = 1 by simp,one_smul] at hh
  change 0 ≤ _ - 2*m*m + m^2 at hh
  change m^2 ≤ _
  linarith

/-- A projected endpoint is dominated by the unconditioned norm, with
a factor four for fixing the two spins and at most C remaining cell
projections of norm two. The second moment is a separate input. -/
inductive LocalProjection {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (g : Ω → ℝ) (C r : ℕ) (loss : ℝ) : Prop
  | records {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
      (f : A → ℝ) (hi : Integrable g ν) (hf : Integrable f μ)
      (hs : Integrable (fun x => f x ^ 2) μ)
      (restrict : (∫ u, |g u| ∂ν) ≤ 4 * 2^C * ∫ x, |f x| ∂μ)
      (moment : ProjectedMoment r loss (∫ x, f x^2 ∂μ)) :
      LocalProjection ν g C r loss

theorem endpoint_from_rectangles {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {g : Ω → ℝ} {C r : ℕ} {loss : ℝ} (h : LocalProjection ν g C r loss) :
    EndBound ν g (C - loss*r) := by
  cases h with
  | records μ f hi hf hs hr hM =>
    have h₁ := (first_from_second hf hs).trans (projected_decay hM)
    have h₂ : (∫ x, |f x| ∂μ) ≤ exp (-(loss*r)) := by
      apply le_of_sq_le_sq _ (exp_pos _).le
      rw [sq (exp _),← exp_add,show -(loss*r) + -(loss*r) = -2*loss*r by ring]
      exact h₁
    have h₃ : (2:ℝ)^C ≤ exp C := by
      have hh : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
      simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) hh C
    refine ⟨hi,hr.trans ?_⟩
    rw [sub_eq_add_neg,exp_add,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num)) h₂
      (integral_nonneg fun _ => abs_nonneg _) (by positivity)

variable {Ω I X : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [DecidableEq X]

/-- A single pattern is controlled by applying local projection estimates
to any separated subset of its defective neighborhoods. -/
def RectanglePattern (ν : Measure Ω) (m : Ω → Finset I → ℝ) (i j : I)
    (F : Finset I → Finset X) (t : Finset X × Finset X) (W : Labels) (L : ℕ) (loss : ℝ) :=
  ∃ A : Labels, ∀ T ⊆ W, separated 5 T →
    LocalProjection ν (value m F t.1 (fun _ => 1)) (L*W.card) (T ∩ A).card loss ∧
    LocalProjection ν (value m F t.1 (walshSign j)) (L*W.card) (T ∩ A).card loss ∧
    LocalProjection ν (value m F t.2 (walshSign i)) (L*W.card) (T \ A).card loss ∧
    LocalProjection ν (value m F t.2 (fun S => walshSign i S * walshSign j S))
      (L*W.card) (T \ A).card loss

theorem assigned_rectangles {ν : Measure Ω} {m : Ω → Finset I → ℝ} {i j : I}
    {F : Finset I → Finset X} {t : Finset X × Finset X} {W : Labels} {L : ℕ} {loss : ℝ}
    (h : RectanglePattern ν m i j F t W L loss) : Assigned ν m i j F t W.card L loss := by
  obtain ⟨A,ha⟩ := h
  apply assign_two_copies W A
  intro T ht hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha T ht hs
  rw [← Nat.cast_mul]
  exact ⟨endpoint_from_rectangles h₁, endpoint_from_rectangles h₂,
    endpoint_from_rectangles h₃, endpoint_from_rectangles h₄⟩

end
end FinalLayer
