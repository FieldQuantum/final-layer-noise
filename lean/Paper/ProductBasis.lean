import Paper.ReadoutSeeds

/-! Fixed, site-dependent measurement rotations and a common depolarizing rate.
The input table is rounded after the rotations have been absorbed into the gates.
The readout consumes two independent b-bit words per site. -/
set_option autoImplicit false
namespace Paper.ProductBasis
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.AdaptiveWindow
open Paper.FinitePrecision Paper.GatePrecision Paper.IntegerQuery Paper.Consequences
open Paper.SpecialUnitary Paper.ReadoutSeeds
noncomputable section

variable {L d b : ℕ} {γ : ℝ}

/-- Uniform seed law of the integer sampler on the encoded circuit. For b > 0
exactly half the tickets give a zero when a site is filled. -/
def law (γ : ℝ) (w b : ℕ) (U : Gates L d) (x : Site L → Bool) : ℝ :=
  ((univ.filter fun r : Seed L b =>
    simulate (table U (L*L+b)) w (threshold b γ) (2^(b-1)) r = x).card : ℝ) /
      Fintype.card (Seed L b)

theorem law_eq (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hb : 0 < b) (w : ℕ) (U : Gates L d) :
    law γ w b U = fill (down b γ) (1/2) (seedLaw U w (L*L+b) b) := by
  have hg : threshold b γ ≤ 2^b := by
    have h : (threshold b γ : ℝ) ≤ 2^b :=
      (div_le_one (by positivity : (0 : ℝ) < 2^b)).mp
        ((down_bounds b hγ).2.1.trans hγ')
    exact_mod_cast h
  have hu : 2^(b-1) ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have he : ((↑((2:ℕ)^(b-1))) : ℝ) / 2^b = 1/2 := by
    cases b with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_one, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      exact (div_mul_eq_div_div _ _ _).trans (by rw [div_self (by positivity)])
  funext x
  exact (simulate_law U (L*L+b) w hg hu x).trans (by rw [he]; rfl)

def error (L d w b : ℕ) (γ : ℝ) (U : Gates L d) : ℝ :=
  tv (fill γ (1/2) (marginalDist (circuitBorn L d U))) (law γ w b U)

theorem measurable_error (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hb : 0 < b) (w : ℕ) :
    Measurable (error L d w b γ) := by
  unfold error
  simp only [law_eq hγ hγ' hb]
  unfold tv fill push
  refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
  apply continuous_abs.measurable.comp
  simp only [seedLaw_eq]
  exact (Finset.measurable_sum _ fun S _ => measurable_const.mul
    (Finset.measurable_sum _ fun z _ =>
      (Finset.measurable_sum _ fun y _ => (continuous_circuitBorn L d y).measurable).mul
        measurable_const)).sub
    (Finset.measurable_sum _ fun S _ => measurable_const.mul
      (Finset.measurable_sum _ fun z _ =>
        (measurable_rule (univ \ S) w (L*L+b) b z).mul measurable_const))

/-- The mask contributes at most n/2^b beyond the retained error.
The exact fair filler costs no additional TV. -/
theorem pointwise (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hb : 0 < b) (w : ℕ) (U : Gates L d) :
    error L d w b γ U ≤ (∑ S, maskWeight γ S * maskTV L d w b S U) +
      ↑(L*L) * (1/2^b) := by
  unfold error
  rw [law_eq hγ hγ' hb]
  apply (tv_triangle _ (fill γ (1/2) (seedLaw U w (L*L+b) b)) _).trans
  apply add_le_add
  · exact tv_readout (w := fun S : Finset (Site L) => maskWeight γ S)
      (fun _ => mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))
      (fun S => marginalDist (circuitBorn L d U) (univ \ S))
      (fun S => seedLaw U w (L*L+b) b (univ \ S))
      _ (fillKernel_stochastic (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  · obtain ⟨hg,hg',eg⟩ := down_bounds b hγ
    apply (Readout.readout_tv (seedLaw U w (L*L+b) b)
      (fun T z => by rw [seedLaw_eq]; exact WindowRule.law_nonneg _ _ _ _)
      (fun T => by rw [seedLaw_eq]; exact WindowRule.law_sum_one _ _ _)
      hg hg' hγ' (by norm_num : (0:ℝ) ≤ 1/2) le_rfl (by norm_num)).trans
    rw [sub_self, add_zero]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans eg) (by positivity)

theorem fair_budget {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    let b := coinBits n (ε/2)
    0 < b ∧ (n : ℝ) * (1/2^b) ≤ ε/8 := by
  intro b
  have h : (n : ℝ) * (1/2^b + 1/2^b) ≤ ε/2/2 :=
    Readout.readout_budget hn (half_pos hε)
  refine ⟨Nat.pos_of_ne_zero (fun hz => ?_), by linarith⟩
  rw [hz, pow_zero, div_one] at h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Fixed left factors may be arbitrary U(4) gates. The estimate uses the
retained guarantee for those factors, without changing the law of the input. -/
theorem shifted_bound {K ε : ℝ} (h : Guarantee d K) (hn : 2 ≤ L*L)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hr : K * log (↑(L*L) / (ε/2)) ≤ ↑(L*L) * γ) (W : Gates L d) :
    let w := window L (K * log (↑(L*L) / (ε/2)))
    let b := coinBits (L*L) (ε/2)
    let μ := productHaar (CircuitIndex L d)
    let f := fun A => error L d w b γ (W * embed A)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ 5*ε/8 := by
  intro w b μ f
  let g := fun A => ∑ S, maskWeight γ S * maskTV L d w b S (W * embed A)
  have hg : Integrable g μ ∧ (∫ A, g A ∂μ) ≤ ε/2 :=
    h L (ε/2) γ hn (half_pos hε) (by linarith) hγ hγ' hr W
  obtain ⟨hb,hb'⟩ := fair_budget (show 0 < L*L by omega) hε hε'
  have he (A) : f A ≤ g A + ε/8 :=
    (pointwise hγ hγ' hb w (W * embed A)).trans (add_le_add le_rfl hb')
  have hi : Integrable (fun A => g A + ε/8) μ := hg.1.add (integrable_const _)
  have hf : Integrable f μ := by
    apply hi.mono' ((measurable_error hγ hγ' hb w).comp
      (measurable_embed.const_mul W)).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun A => ?_
    change ‖f A‖ ≤ g A + ε/8
    rw [Real.norm_of_nonneg (show 0 ≤ f A from
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))]
    exact he A
  refine ⟨hf,(integral_mono hf hi he).trans ?_⟩
  rw [integral_add hg.1 (integrable_const _)]
  have hc : (∫ _ : SpecialGates L d, ε/8 ∂μ) = ε/8 := by simp [μ]
  rw [hc]
  linarith [hg.2]

/-- On the range L,d ≥ 2 each site has a last gate. Absorb the exact rotation
there, before calling `table`. -/
def rotate (V : Site L → Gate Qubit) (U : Gates L d) : Gates L d :=
  if h : 2 ≤ L ∧ 2 ≤ d then
    absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty h.1 h.2) V * U
  else U

/-- Product-basis readout from the SU(4) product ensemble. Each V i is a fixed
pre-measurement rotation. The constant K is independent of V, L, γ and ε.
The error is measured against the unrounded rotated Born distribution after
independent replacement of each bit by a fair bit at rate γ. -/
theorem channel_bound :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (V : Site L → Gate Qubit) (γ ε : ℝ),
        2 ≤ L → 0 ≤ γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
        let z := K * log (↑(L*L) / (ε/2))
        let w := window L z
        let b := coinBits (L*L) (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => tv
          (fill γ (1/2) (marginalDist (bornProb (applyAllSingles V (circuitState L d (embed A))))))
          (law γ w b (rotate V (embed A)))
        z ≤ ↑(L*L) * γ → Integrable f μ ∧ (∫ A, f A ∂μ) ≤ 5*ε/8 := by
  obtain ⟨d₀,h16,h⟩ := finite_retained
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨K,hK,hg⟩ := h d hd
  refine ⟨K,hK,?_⟩
  intro L V γ ε hL hγ hγ' hε hε' z w b μ f hr
  have hd' : 2 ≤ d := by omega
  let W := absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd') V
  have he : f = fun A => error L d w b γ (W * embed A) := by
    funext A
    unfold f rotate
    rw [dif_pos ⟨hL,hd'⟩, circuitState_absorb_singles hL hd' V (embed A)]
    rfl
  rw [he]
  exact shifted_bound hg (by nlinarith) hε hε' hγ hγ' hr W

/-- For a fixed positive rate and accuracy the short-window guarantee holds
on all sufficiently large grids. The grid threshold is independent of V. -/
theorem eventual_bound :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ γ ε : ℝ, 0 < γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ V : Site L → Gate Qubit,
          let w := ⌈K * log (↑(L*L) / (ε/2))⌉₊
          let b := coinBits (L*L) (ε/2)
          let μ := productHaar (CircuitIndex L d)
          let f := fun A => tv
            (fill γ (1/2) (marginalDist (bornProb (applyAllSingles V (circuitState L d (embed A))))))
            (law γ w b (rotate V (embed A)))
          1 ≤ w ∧ w ≤ L/4 ∧ Integrable f μ ∧ (∫ A, f A ∂μ) ≤ 5*ε/8 := by
  obtain ⟨d₀,h16,h⟩ := channel_bound
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨K,hK,hg⟩ := h d hd
  refine ⟨K,hK,fun γ ε hγ hγ' hε hε' => ?_⟩
  obtain ⟨L₀,hL⟩ := feasible_windows hK hγ (half_pos hε) (by linarith)
  refine ⟨L₀,?_⟩
  intro L hl V w b μ f
  obtain ⟨h2,hlo,hhi,hr⟩ := hL L hl
  refine ⟨hlo,hhi,?_⟩
  simpa only [window, if_pos hhi] using hg L V γ ε h2 hγ.le hγ' hε hε' hr

end
end Paper.ProductBasis
