import Paper.NewLogScaleMask
import Paper.NewBoundsFloor
import Paper.NewBoundsAll
import Paper.CyclePrecisionWorst

/-!
# A constant positive overlap with the actual noisy output

The program uses artificial dyadic mask tickets even when the true
replacement probability is zero. Its retained error is controlled at
constant precision. A no-flip term in the true channel and a fair guess
on the artificial mask preserve a positive fraction of the overlap.
-/
set_option autoImplicit false
namespace Paper.NewLogScale
open Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.OracleInput Paper.ChannelsConcrete Paper.SpecialUnitary
noncomputable section
variable {σ : ℕ → Fin 4} {L d K T j g M A : ℕ} {C c γ : ℝ}

open Finset Paper.Sampler

/-- The law of the modified program uses only the gate transcript. -/
def extraLaw (o : Service σ L d) (T j K M g : ℕ) :=
  OracleInput.law (CyclePrecision.build (wire (allowance d T j (L*L) M) M (o.transcript M)))
    (rows L K M) (bits (L*L) M) g (2^bits (L*L) M/2)

theorem extra_measurable {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (T j K M g : ℕ) (x : Site L → Bool) :
    Measurable (fun X => extraLaw (o X) T j K M g x) := by
  exact (measurable_of_countable (fun z : Raw σ L d =>
    OracleInput.law (CyclePrecision.build (wire (allowance d T j (L*L) M) M z))
      (rows L K M) (bits (L*L) M) g (2^bits (L*L) M/2) x)).comp (ho.transcript M)

theorem extra_tv_measurable (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (T j K M g : ℕ) :
    Measurable (fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ')
      (state σ L d (embed X))) (extraLaw (o X) T j K M g)) := by
  unfold tv
  refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
  exact continuous_abs.measurable.comp
    ((target_measurable hγ hγ' x).sub (extra_measurable ho T j K M g x))

/-- The accuracy of the actual retained integer sampler is charged inside
the overlap factor. In particular, no reciprocal of that factor enters M. -/
theorem extra_pointwise (K : ℕ)
    (hg : g ≤ 2^bits (L*L) M)
    (hu : (↑(L*L):ℝ) * (g / (2:ℝ)^bits (L*L) M) ≤ (A:ℝ)+1)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hr : (↑(L*L):ℝ) * γ ≤ (A:ℝ))
    {o : Service σ L d} {X : Ensemble σ L d} (hs : o.Model (embed X) γ T j) :
    tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed X)))
        (extraLaw o T j K M g) ≤
      1 - gain A * (3/4 - majorant σ L d K M (g / (2:ℝ)^bits (L*L) M) X) := by
  let b := bits (L*L) M
  let ls := CyclePrecision.build (wire (allowance d T j (L*L) M) M (o.transcript M))
  let w := rows L K M
  let p := born σ L d (embed X)
  let t := noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed X))
  have ht : ∑ x, t x = 1 := by
    rw [show t = SquareFar.depol γ p from SquareFar.noisyBorn_depolarizing _ _ _]
    exact SquareFar.depol_sum γ (born_sum σ L d (embed X))
  let r : ℝ := g / (2:ℝ)^b
  have h₀ : 0 ≤ r := by unfold r; positivity
  have h₁ : r ≤ 1 := OracleInput.fraction_le hg
  have hm : (Fintype.card (Site L):ℝ) * r ≤ (A:ℝ) + 1 := by simpa [Site] using hu
  have hh := guess_average h₀ h₁ hm (born_nonneg σ L d (embed X)) (born_sum σ L d (embed X))
    ht (NewBounds.cycle_floor hγ hγ' hr (embed X))
    (fun R => (OracleInput.rule ls b).law R w)
    (fun R => WindowRule.law_nonneg _ R w) (fun R => WindowRule.law_sum_one _ R w)
  unfold extraLaw
  rw [simulate_law _ _ hg (Nat.div_le_self _ 2), fair_coin (bits_pos _ _)]
  apply hh.trans
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (gain_pos A).le
  apply sub_le_sub_left
  have ha := CyclePrecision.build_accurate (hs.supplied M).answers
  apply (CyclePrecision.retained_tv_average ha w h₀ h₁).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity))

/-- The special case p = 1 covers grids too small for the unsaturated
artificial loss count. Otherwise the explicit strong estimate applies. -/
theorem extra_majorant (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hk : 0 < K) (hL : 1 ≤ L) (hM : 2 ≤ M)
    (hA : log (8*C) / c ≤ (A:ℝ))
    {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1)
    (hl : r = 1 ∨ (A:ℝ) ≤ (↑(L*L):ℝ) * r) :
    let μ := productHaar (Index σ L d)
    Integrable (majorant σ L d K M r) μ ∧ (∫ X, majorant σ L d K M r X ∂μ) ≤ 1/2 := by
  rcases hl with rfl | hl
  · exact NewBounds.majorant_one σ L d K M hM
  · apply majorant_mean h hK hk hL h₀ h₁ (by norm_num)
      (by linarith only [show (2:ℝ) ≤ M by exact_mod_cast hM])
    right
    rw [show (4:ℝ)*C/(1/2) = 8*C by ring]
    exact hA.trans hl

/-- Uniform low-noise error bound from the charged program's exact law. -/
theorem extra_mean (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hk : 0 < K) (hL : 1 ≤ L) (hM : 2 ≤ M)
    (hA : log (8*C) / c ≤ (A:ℝ))
    (hg : g ≤ 2^bits (L*L) M)
    (hl : (g:ℝ) / 2^bits (L*L) M = 1 ∨ (A:ℝ) ≤ (↑(L*L):ℝ) * (g / (2:ℝ)^bits (L*L) M))
    (hu : (↑(L*L):ℝ) * (g / (2:ℝ)^bits (L*L) M) ≤ (A:ℝ)+1)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hr : (↑(L*L):ℝ) * γ ≤ (A:ℝ))
    {o : Ensemble σ L d → Service σ L d}
    (ho : Service.Regular o) (hs : ∀ X, (o X).Model (embed X) γ T j) :
    let μ := productHaar (Index σ L d)
    let F := fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed X)))
      (extraLaw (o X) T j K M g)
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ 1 - delta A := by
  intro μ F
  let r := (g:ℝ) / 2^bits (L*L) M
  obtain ⟨hi,he⟩ := extra_majorant h hK hk hL hM hA (r := r)
    (by unfold r; positivity) (OracleInput.fraction_le hg) hl
  let B := majorant σ L d K M r
  let G := fun X => 1 - gain A * (3/4 - B X)
  have hsub : Integrable (fun X => 3/4 - B X) μ := (integrable_const _).sub hi
  have hG : Integrable G μ := (integrable_const _).sub (hsub.const_mul _)
  have hle : F ≤ G := fun X => extra_pointwise K hg hu hγ hγ' hr (hs X)
  have hF : Integrable F μ := by
    refine hG.mono' (extra_tv_measurable hγ hγ' ho T j K M g).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => ?_)
    have hp : 0 ≤ F X := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    rw [Real.norm_of_nonneg hp]
    exact hle X
  refine ⟨hF, (integral_mono hF hG hle).trans ?_⟩
  unfold G
  rw [integral_sub (integrable_const _) (hsub.const_mul _), integral_const_mul,
    integral_sub (integrable_const _) hi, integral_const, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  apply sub_le_sub_left
  rw [delta, div_eq_mul_one_div (gain A)]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) (gain_pos A).le

end
end Paper.NewLogScale
