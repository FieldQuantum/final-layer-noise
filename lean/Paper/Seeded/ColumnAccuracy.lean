import Paper.Seeded.ColumnMean
import Paper.Seeded.ColumnSample
import Paper.Seeded.PhaseCircuit
import Paper.Seeded.SpecialHaar

/-!
# Average TV of the executable sampler for approximate inputs

Haar averaging is over the exact physical circuit. Only the code delivered
by a measurable additive approximation is used at run time. The comparison
with U(4) moves the exact Born law across the phase map, without moving
rounding across that map. The mask may be rounded in either direction.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnAccuracy
open Real Finset MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.HaarMeasure Paper.Seeded.FinitePrecision Paper.Seeded.AdaptiveWindow
open Paper.Seeded.ChannelsConcrete Paper.Seeded.Sampler Paper.Seeded.ColumnMean Paper.Seeded.ColumnPrecision
open Paper.Seeded.ColumnSample Paper.Seeded.ColumnNoise Paper.Seeded.SpecialHaar Paper.Seeded.PhaseCircuit

noncomputable section
variable {L d b : ℕ} {ε γ K : ℝ} {E : Encoder} {z : ℤ}

def precision (L d b : ℕ) := GatePrecision.precision L d (L*L+b)

def error (L d w b : ℕ) (E : Encoder) (z : ℤ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (U : Gates L d) : ℝ :=
  tv (noisyBorn (depolarizingChannel γ hg hg') (circuitState L d U))
    (distribution (coded E U) d w b z)

theorem measurable_error (hE : Measurable E) (w b : ℕ) (z : ℤ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    Measurable (error L d w b E z hg hg') := by
  let N := depolarizingChannel γ hg hg'
  have hn (x : Site L → Bool) : Measurable (fun U : Gates L d =>
      noisyBorn N (circuitState L d U) x) := by
    unfold noisyBorn
    exact Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
      ((Complex.continuous_conj.measurable.comp (continuous_circuitState L d a).measurable).mul
        measurable_const).mul (continuous_circuitState L d c).measurable)
  have hq (x : Site L → Bool) : Measurable (fun U : Gates L d =>
      distribution (coded E U) d w b z x) := by
    let f := fun U : Gates L d => distribution (coded E U) d w b z x
    let g := fun U : Gates L d => fun k => E (U k)
    have he : f = (f ∘ Function.invFun g) ∘ g := by
      funext U
      have hi : g (Function.invFun g (g U)) = g U := Function.invFun_eq ⟨U, rfl⟩
      have hc : coded E (Function.invFun g (g U)) = coded E U :=
        LightCone.circuitLayers_map_congr E (congrFun hi)
      simp only [Function.comp_apply, f, hc]
    change Measurable f
    rw [he]
    exact (measurable_of_countable _).comp
      (measurable_pi_lambda _ fun k => hE.comp (measurable_pi_apply k))
  exact (Finset.measurable_sum _ fun x _ => continuous_abs.measurable.comp ((hn x).sub (hq x))).div measurable_const

def phase (U : Gates L d) : Gates L d := fun j => project (U j)

theorem phase_same (U : Gates L d) : SamePhase U (phase U) :=
  fun j => project_phase (U j)

def projected (E : Encoder) (b : ℕ) : Rules L d :=
  fun U => rule E (phase U) (L*L+b) b

theorem projected_good (hE : Measurable E) (hc : Close (precision L d b) E) (w : ℕ) :
    Good (projected (L := L) (d := d) E b) w b := by
  constructor
  · intro T y
    exact (measurable_rule hE T w (L*L+b) b y).comp (circuit_preserving _).measurable
  · intro U
    have h := rule_accuracy (phase U) (L*L+b) b hc
    rwa [born_eq (phase_same U)] at h

theorem bits_pos (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) :
    1 ≤ coinBits (L*L) (ε/2) := by
  have hx : (1:ℝ) < 4 * ↑(L*L) / (ε/2) := by
    rw [lt_div_iff₀ (by positivity)]
    have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast (show 1 ≤ L*L by nlinarith)
    linarith
  exact Nat.ceil_pos.mpr (div_pos (log_pos hx) (log_pos (by norm_num)))

theorem pointwise (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (w : ℕ) (hb : b = coinBits (L*L) (ε/2))
    (hc : Close (precision L d b) E) (hz : |(z : ℝ)/2^b - γ| ≤ 1/2^b) (U : Gates L d) :
    error L d w b E z hg hg' (phase U) ≤ risk γ w (projected E b) U + ε / 4 := by
  have hb' : 1 ≤ b := hb.symm ▸ bits_pos hL he he'
  let g := (clip b z : ℝ) / 2^b
  have h₀ : 0 ≤ g := by unfold g; positivity
  have h₁ : g ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast clip_le b z
  let q := projected E b U
  let F := fill γ (1/2) (fun T => q.law T w)
  unfold error
  rw [ColumnNoise.depolarizing hg hg', ColumnSample.law hc _ _ (L*L+b) hb']
  change tv (fill γ (1/2) (marginalDist (circuitBorn L d (phase U))))
    (fill g (1/2) (fun T => q.law T w)) ≤ _
  rw [born_eq (phase_same U)]
  refine (tv_triangle _ F _).trans (add_le_add ?_ ?_)
  · exact tv_readout (w := fun S : Finset (Site L) => maskWeight γ S)
      (fun _ => mul_nonneg (pow_nonneg hg _) (pow_nonneg (sub_nonneg.mpr hg') _))
      (fun S => marginalDist (circuitBorn L d U) (univ \ S))
      (fun S => q.law (univ \ S) w) _ (fillKernel_stochastic (by norm_num) (by norm_num))
  · refine (mask_error h₀ h₁ hg hg' _ (by norm_num) (by norm_num) (fun T => q.law T w)
      (fun T => q.law_nonneg T w) (fun T => q.law_sum_one T w)).trans ?_
    have ha := BandReadout.readout_budget hL he
    dsimp only at ha
    rw [← hb] at ha
    exact (mul_le_mul_of_nonneg_left ((clip_error hg hg' hz).trans
      (le_add_of_nonneg_right (by positivity))) (by positivity)).trans ha

/-- The real-valued TV here is the law of the finite execution with three
seed arrays. The only conditions on the approximation are measurability
and the stated absolute errors. -/
theorem accuracy (hr : Ready d K)
    (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (ht : K * log (2/ε) ≤ ↑(L*L) * γ) (hE : Measurable E)
    (hb : b = coinBits (L*L) (ε/2))
    (hc : Close (precision L d b) E) (hz : |(z : ℝ)/2^b - γ| ≤ 1/2^b) :
    let w := window L (K * log (2 * ↑(L*L) / ε))
    let μ := circuitSU (Fin (circuitEdges L d).length)
    let F := error L d w b E z hg hg'
    Integrable F μ ∧ (∫ U, F U ∂μ) ≤ ε := by
  intro w μ F
  have hR := projected_good hE hc w
  have h₁ := ColumnMean.integrable hR γ
  have h₂ := h₁.add (integrable_const (ε/4))
  have hm : Measurable F := measurable_error hE w b z hg hg'
  have hp := circuit_preserving (Fin (circuitEdges L d).length)
  have h₃ : Integrable (F ∘ phase) (circuitHaar (Fin (circuitEdges L d).length)) := by
    apply h₂.mono' (hm.comp hp.measurable).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun U => ?_
    have hn : 0 ≤ F (phase U) :=
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    change ‖F (phase U)‖ ≤ _
    rw [Real.norm_of_nonneg hn]
    exact pointwise hL he he' hg hg' w hb hc hz U
  constructor
  · unfold μ
    rw [← hp.map_eq]
    exact (integrable_map_measure hm.aestronglyMeasurable hp.measurable.aemeasurable).mpr h₃
  · rw [show μ = circuitSU (Fin (circuitEdges L d).length) from rfl, transfer F hm]
    refine (integral_mono h₃ h₂ (pointwise hL he he' hg hg' w hb hc hz)).trans ?_
    rw [integral_add' h₁ (integrable_const (ε/4)), show (∫ _ : Gates L d, ε/4 ∂circuitHaar (Fin (circuitEdges L d).length)) = ε/4 by simp]
    have hmean := hr L ε γ hL he he' hg hg' ht
    dsimp only at hmean
    rw [← hb] at hmean
    exact (add_le_add (hmean _ hR) le_rfl).trans (by linarith)

end
end Paper.Seeded.ColumnAccuracy
