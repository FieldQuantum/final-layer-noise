import Paper.RouteConditionalHidden
import Paper.RouteConditional
import Paper.ReviewS8squareDecay
import Paper.ReviewIterateRow

/-!
# Hidden-mask prediction in the actual noisy output distribution

For a logarithmic window at logarithmic mean loss the probability of
any loss at the target or in the window tends to zero. The retained
prediction estimate therefore also controls the true noisy conditionals.
-/

set_option autoImplicit false
namespace Paper.RouteConditional.Hidden
open Finset Real Filter Topology MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.SquareFar (depol depol_nonneg logRate logWindow logRate_nonneg)
open Paper.ReviewS8square (maskShift mean_shift shift_decay)
open Paper.Empirical (bitError bit_error_eq)
open Paper.SpecialUnitary (embed productHaar SU4 measurable_embed)
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {σ : ℕ → Fin 4} {L d w : ℕ} {γ C c A : ℝ}

theorem window_size (w : ℕ) (i : Site L) : (insert i (windowOf w i)).card ≤ (w+1)*L := by
  have hr (v : Site L) (hv : v ∈ insert i (windowOf w i)) :
      v.1.val ≤ i.1.val ∧ i.1.val ≤ v.1.val + w := by
    rcases mem_insert.mp hv with rfl|hv
    · omega
    have h := (mem_filter.mp hv).1
    rw [ReviewIterate.Row.past_iff] at h
    exact ⟨by omega,(mem_filter.mp hv).2⟩
  let M := range (w+1) ×ˢ (univ : Finset (Fin L))
  rw [show (w+1)*L = M.card by simp [M]]
  apply card_le_card_of_injOn (fun v : Site L => (i.1.val - v.1.val, v.2))
  · exact fun v hv => mem_product.mpr ⟨mem_range.mpr (by have := hr v hv; omega),mem_univ _⟩
  · intro x hx y hy h
    have hxy := (Prod.mk.inj h).1
    exact Prod.ext (Fin.ext (by have := hr x hx; have := hr y hy; omega)) (Prod.mk.inj h).2

/-- Only the full noisy law appears in the predictor and in the
expectation over its history. The sampled mask is absent. -/
def noisyError (σ : ℕ → Fin 4) (d w : ℕ) (γ : ℝ) (i : Site L)
    (U : Index σ L d → SU4) :=
  bitError (depol γ (born σ L d (embed U))) univ w i

/-- The joint-TV interpretation holds directly for the Kraus readout. -/
theorem noisy_product (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (w : ℕ) (i : Site L)
    (U : Index σ L d → SU4) :
    let P := ChannelsConcrete.noisyBorn (ChannelsConcrete.depolarizingChannel γ h₀ h₁)
      (state σ L d (embed U))
    noisyError σ d w γ i U = tv (marginalDist P (insert i (pastOf i)))
      (conditionalProduct P (pastOf i) (windowOf w i) i) := by
  dsimp only
  rw [SquareFar.noisyBorn_depolarizing h₀ h₁]
  have h := bit_error_product (depol_nonneg h₀ h₁ (born_nonneg σ L d (embed U))) (mem_univ i) w
  dsimp only at h
  rw [retainedWindow,Finset.univ_inter,Finset.univ_inter] at h
  exact h

theorem noisy_measurable (σ : ℕ → Fin 4) (d w : ℕ) (γ : ℝ) (i : Site L) :
    Measurable (noisyError σ d w γ i) := by
  let p := fun U => depol γ (born σ L d (embed U))
  have hm (x : Site L → Bool) : Measurable (fun U => p U x) :=
    Finset.measurable_sum _ fun y _ =>
      ((born_continuous σ L d y).measurable.comp measurable_embed).mul measurable_const
  have hc (H : Finset (Site L)) (x : Site L → Bool) :
      Measurable (fun U => condSpinOn (p U) H i x) := by
    have hv : Measurable (fun U => marginalOn (p U) H x) :=
      Finset.measurable_sum _ fun y _ => hm y
    have hz : Measurable (fun U =>
        ∑ y ∈ univ.filter (fun y => agreeOn H x y ∧ y i = false), p U y) :=
      Finset.measurable_sum _ fun y _ => hm y
    have hr : Measurable (fun U => condFalseOn (p U) H i x) :=
      Measurable.ite (measurableSet_eq_fun hv measurable_const) measurable_const (hz.div hv)
    exact (measurable_const.mul hr).sub measurable_const
  unfold noisyError
  simp only [bit_error_eq,deltaSite,mem_univ,if_true]
  exact (Finset.measurable_sum _ fun x _ =>
    (hm x).mul (continuous_abs.measurable.comp ((hc _ x).sub (hc _ x)))).div measurable_const

theorem from_retained (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (i : Site L)
    (hi : Integrable (maskShift σ d w γ i) (productHaar (Index σ L d))) :
    let μ := productHaar (Index σ L d)
    let f := noisyError σ d w γ i
    Integrable f μ ∧ 0 ≤ ∫ U, f U ∂μ ∧
      (∫ U, f U ∂μ) ≤ (∫ U, maskShift σ d w γ i U ∂μ) / 2 + (w+1:ℝ)*L*(2*γ) := by
  intro μ f
  let D := (w+1:ℝ)*L*(2*γ)
  have hD : (insert i (windowOf w i)).card * (2*γ) ≤ D := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast window_size w i
  have hfn (U) : 0 ≤ f U := (by
    have hp := depol_nonneg h₀ h₁ (born_nonneg σ L d (embed U))
    unfold f noisyError
    rw [bit_error_eq,deltaSite,if_pos (mem_univ i)]
    exact div_nonneg (sum_nonneg fun x _ => mul_nonneg (hp x) (abs_nonneg _)) (by norm_num))
  have hu (U) : f U ≤ maskShift σ d w γ i U / 2 + D :=
    (hidden_bit (born_nonneg σ L d (embed U)) (born_sum σ L d (embed U)) h₀ h₁ w i).trans
      (add_le_add le_rfl hD)
  have hg := (hi.div_const 2).add (integrable_const D)
  have hf : Integrable f μ := hg.mono' (noisy_measurable _ _ _ _ _).aestronglyMeasurable
    (ae_of_all _ fun U => by rw [Real.norm_of_nonneg (hfn U)]; exact hu U)
  refine ⟨hf,integral_nonneg hfn,(integral_mono hf hg hu).trans_eq ?_⟩
  simp only [Pi.add_apply]
  unfold μ
  rw [integral_add (hi.div_const 2) (integrable_const D),integral_div,integral_const]
  simp [D]

theorem hidden_mean (h : GroupAssembly.Scale σ d C c) (hL : 1 ≤ L) (hw : w ≤ L/4)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (i : Site L) :
    let μ := productHaar (Index σ L d)
    let f := noisyError σ d w γ i
    let n := (↑(L*L):ℝ)
    Integrable f μ ∧ 0 ≤ ∫ U, f U ∂μ ∧
      (∫ U, f U ∂μ) ≤ 2*C*(n*exp (-c*w)+exp (-c*(n*γ))) + (w+1:ℝ)*L*(2*γ) := by
  intro μ f n
  obtain ⟨hi,_,he⟩ := mean_shift h hL hw h₀ h₁ i
  obtain ⟨hf,hn,hb⟩ := from_retained h₀ h₁ i hi
  exact ⟨hf,hn,hb.trans (add_le_add (by unfold n; linarith only [he]) le_rfl)⟩

/-- The window correction vanishes as the square grows. -/
theorem correction_zero (hA : 0 ≤ A) :
    Tendsto (fun L : ℕ => (logWindow A L + 1:ℝ)*L*(2*logRate A (L*L)))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun L : ℕ =>
      8*A^2 * (log L ^ 2 / L) + 8*A * (log L / L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id,mul_zero,zero_add] using
      (((isLittleO_pow_log_id_atTop (n:=2)).tendsto_div_nhds_zero.comp hn).const_mul (8*A^2)).add
        ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn).const_mul (8*A))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have h := logRate_nonneg hA (Nat.mul_pos hL hL)
    positivity
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hlog : 0 ≤ A * log (↑(L*L):ℝ) :=
    mul_nonneg hA (log_nonneg (by exact_mod_cast Nat.mul_pos hL hL))
  have h : (logWindow A L:ℝ) ≤ A * log (↑(L*L):ℝ)+1 := (Nat.ceil_lt_add_one hlog).le
  have hg := logRate_nonneg hA (Nat.mul_pos hL hL)
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add h le_rfl) (Nat.cast_nonneg L))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hg)).trans_eq
  rw [logRate,Nat.cast_mul,log_mul hp.ne' hp.ne']
  field_simp
  ring

/-- Uniformity is over the prescribed target and cyclic schedule.
The average is taken after the two noisy conditionals are evaluated. -/
theorem hidden_decay (hd : 550 ≤ d) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A ≥ A₀, Tendsto (logRate A) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
        let γ := logRate A (L*L)
        let w := logWindow A L
        0 ≤ γ ∧ γ ≤ 1 ∧ w ≤ L/4 ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ i : Site L,
          let μ := productHaar (Index σ L d)
          let f := noisyError σ d w γ i
          Integrable f μ ∧ 0 ≤ ∫ U, f U ∂μ ∧ (∫ U, f U ∂μ) < ε := by
  obtain ⟨A₀,hA₀,H⟩ := shift_decay hd
  refine ⟨A₀,hA₀,fun A hA => ⟨(H A hA).1,?_⟩⟩
  intro ε hε
  have ht := correction_zero (hA₀.le.trans hA)
  filter_upwards [(H A hA).2 ε hε, ht.eventually_lt_const (half_pos hε)] with L hL he
  intro γ w
  obtain ⟨h₀,h₁,hw,hb⟩ := hL
  refine ⟨h₀,h₁,hw,?_⟩
  intro σ hσ i μ f
  obtain ⟨hi,_,hu⟩ := hb hσ i
  obtain ⟨hf,hn,h⟩ := from_retained h₀ h₁ i hi
  exact ⟨hf,hn,h.trans_lt (by linarith only [he,hu])⟩

end
end Paper.RouteConditional.Hidden
