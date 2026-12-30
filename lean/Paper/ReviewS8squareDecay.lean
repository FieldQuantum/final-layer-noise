import Paper.LiteralScale
import Paper.ReviewS8squareShift
import Paper.SquareFarProgram

/-!
# Conditional prediction under a vanishing rate of losses

The expectation uses the ideal outcome history for the sampled mask,
followed by the mask average and the product SU(4) circuit average.
This quantifies the conditional correlations in the discussion in the
same spin convention as the manuscript.
-/

set_option autoImplicit false
namespace Paper.ReviewS8square
open Finset Real Filter MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.SpecialUnitary (embed productHaar SU4 measurable_embed)
open Paper.DepthGeometry (Cyclic)
open Paper.SquareFar (logRate logWindow logRate_zero logRate_nonneg logWindow_short log_tail)
noncomputable section

variable {σ : ℕ → Fin 4} {L d w : ℕ} {γ C c A : ℝ}

/-- Expected absolute difference between the ideal conditional spins
given the whole past and the last w rows, with a zero contribution on
masks that remove the prediction site. -/
def maskShift (σ : ℕ → Fin 4) (d w : ℕ) (γ : ℝ) (i : Site L)
    (U : Index σ L d → SU4) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S *
    deltaSite (born σ L d (embed U)) (univ \ S) w i

theorem measurable_maskShift (σ : ℕ → Fin 4) (d w : ℕ) (γ : ℝ) (i : Site L) :
    Measurable (maskShift σ d w γ i) := by
  refine Finset.measurable_sum _ fun S _ => measurable_const.mul ?_
  unfold deltaSite
  by_cases h : i ∈ (univ \ S)
  · simp only [if_pos h]
    refine Finset.measurable_sum _ fun x _ =>
      ((born_continuous σ L d x).measurable.comp measurable_embed).mul ?_
    have hm (B : Finset (Site L)) :
        Measurable (fun U => condSpinOn (born σ L d (embed U)) B i x) :=
      (measurable_const.mul ((measurable_condFalseOn B i x).comp measurable_embed)).sub
        measurable_const
    exact continuous_abs.measurable.comp ((hm _).sub (hm _))
  · simp only [if_neg h]
    exact measurable_const

theorem shift_bound (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (w : ℕ) (i : Site L)
    (U : Index σ L d → SU4) :
    0 ≤ maskShift σ d w γ i U ∧
    maskShift σ d w γ i U ≤ 4 * retainedTV σ L d w γ (embed U) := by
  have hn (S : Finset (Site L)) : 0 ≤ maskWeight γ S :=
    mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)
  have hp := born_nonneg σ L d (embed U)
  constructor
  · refine sum_nonneg fun S _ => mul_nonneg (hn S) ?_
    unfold deltaSite
    split
    · exact sum_nonneg fun x _ => mul_nonneg (hp x) (abs_nonneg _)
    · exact le_rfl
  · rw [retainedTV, Finset.mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (deltaSite_le_tv hp _ _ _) (hn S)

/-- Mean absolute conditional spin error, uniformly over the target. -/
theorem mean_shift (h : GroupAssembly.Scale σ d C c) (hL : 1 ≤ L) (hw : w ≤ L/4)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (i : Site L) :
    let μ := productHaar (Index σ L d)
    let f := maskShift σ d w γ i
    let n := (↑(L*L):ℝ)
    Integrable f μ ∧ 0 ≤ ∫ U, f U ∂μ ∧
      (∫ U, f U ∂μ) ≤ 4*C*(n*exp (-c*w)+exp (-c*(n*γ))) := by
  intro μ f n
  obtain ⟨hi,he⟩ := h.retained_ideal L w γ hL hw h0 h1
  have hi' := hi.const_mul 4
  have hf : Integrable f μ := by
    refine Integrable.mono' hi' (measurable_maskShift σ d w γ i).aestronglyMeasurable ?_
    exact ae_of_all _ fun U => by
      rw [Real.norm_eq_abs, abs_of_nonneg (shift_bound h0 h1 w i U).1]
      exact (shift_bound h0 h1 w i U).2
  refine ⟨hf,integral_nonneg fun U => (shift_bound h0 h1 w i U).1,?_⟩
  have hh := integral_mono hf hi' (fun U => (shift_bound h0 h1 w i U).2)
  rw [integral_const_mul] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left he (by norm_num))

theorem log_bound (hc : 0 < c) (hA : 2/c ≤ A) (hL : 1 ≤ L) :
    let n := (↑(L*L):ℝ)
    n*exp (-c*logWindow A L) + exp (-c*(n*logRate A (L*L))) ≤ n⁻¹ + (n⁻¹)^2 := by
  intro n
  have hn : 1 ≤ L*L := Nat.mul_pos hL hL
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  refine add_le_add ?_ ?_
  · have hw : A * log (↑(L*L) : ℝ) ≤ logWindow A L := Nat.le_ceil _
    refine (mul_le_mul_of_nonneg_left (log_tail hc hA hn hw) hn'.le).trans_eq ?_
    change n * (n⁻¹)^2 = _
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
  · exact log_tail hc hA hn (by unfold n; rw [logRate, mul_div_cancel₀ _ hn'.ne'])

/-- The rate and window are independent of the target. At logarithmic
expected loss the contribution from every prediction tends to zero,
uniformly in the choice of cyclic schedule. -/
theorem shift_decay (hd : 550 ≤ d) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A ≥ A₀, Tendsto (logRate A) atTop (nhds 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
      let γ := logRate A (L*L)
      let w := logWindow A L
      0 ≤ γ ∧ γ ≤ 1 ∧ w ≤ L/4 ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ i : Site L,
        let μ := productHaar (Index σ L d)
        let f := maskShift σ d w γ i
        Integrable f μ ∧ 0 ≤ ∫ U, f U ∂μ ∧ (∫ U, f U ∂μ) < ε := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  have hp : 0 < 2/c := by positivity
  refine ⟨2/c,hp,fun A hA => ⟨logRate_zero A,?_⟩⟩
  intro ε hε
  have ha := hp.le.trans hA
  have hs : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using (tendsto_pow_atTop (by decide : 2 ≠ 0) :
      Tendsto (fun L : ℕ => L^2) atTop atTop)
  have hn : Tendsto (fun L : ℕ => (↑(L*L):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have ht : Tendsto (fun L : ℕ => 4*C*((↑(L*L):ℝ)⁻¹ + ((↑(L*L):ℝ)⁻¹)^2)) atTop
      (nhds 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] using
      (hn.inv_tendsto_atTop.add (hn.inv_tendsto_atTop.pow 2)).const_mul (4*C)
  filter_upwards [eventually_ge_atTop 1, logWindow_short ha,
    hs.eventually ((logRate_zero A).eventually_le_const zero_lt_one),
    ht.eventually_lt_const hε] with L hL hw hg he
  have h0 := logRate_nonneg ha (Nat.mul_pos hL hL)
  refine ⟨h0,hg,hw,?_⟩
  intro σ hσ i μ f
  obtain ⟨hi,hf,h⟩ := mean_shift (H hσ) hL hw h0 hg i
  exact ⟨hi,hf,(h.trans (mul_le_mul_of_nonneg_left (log_bound hc hA hL)
    (mul_nonneg (by norm_num) (zero_le_one.trans hC)))).trans_lt he⟩

end
end Paper.ReviewS8square
