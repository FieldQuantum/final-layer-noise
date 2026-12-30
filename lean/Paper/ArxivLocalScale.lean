import Paper.ReviewWholeLimits
import Paper.ReviewSlideMidpoint

/-!
# SM S3, the two local contraction rates and the area remainders

The original argument charges up to eight edges per gate (SM 884–914).
Charging the changed site allows four (SM 1471). The latter doubles α,
so an upper bound proved only for its faster exponential decay does not
by itself settle the original rate. We prove the slower estimate directly.

The two rates share the same d⁻¹² correction. The bounds below use exactly
t₀ = ⌊d/2⌋ and r = ⌊(d - t₀)/4⌋, including odd depths. All bounds in SM
1474 hold uniformly over admissible widths, rectangles and patterns.
-/

set_option autoImplicit false
namespace Paper.ArxivLocalScale
open Finset Real Filter Topology
open Paper.CoarseGrid (forwardAlpha)
open Paper.CycleCircuit.Local (threshold depth_large alpha_positive)
open Paper.FixedInterfaces (StrictMarkedSweep strictUpdates strict_many_bad_edges)
open Paper.ReviewSlide (Box Copies four_charges)
open Paper.ReviewSlide.Box (cycles)
noncomputable section

variable {L d K V : ℕ}

/-- SM 894, 914. -/
def originalAlpha (d : ℕ) : ℝ := (log (5/4) / 8) / (12 * log d)

/-- SM 1471. The bound in V2's `ReviewWhole.remainders` uses this rate. -/
def improvedAlpha (d : ℕ) : ℝ := (log (5/4) / 4) / (12 * log d)

theorem original_eq (d : ℕ) : originalAlpha d = forwardAlpha d := by
  unfold originalAlpha forwardAlpha
  rw [div_div]
  ring

theorem improved_eq (d : ℕ) : improvedAlpha d = 2 * forwardAlpha d := by
  unfold improvedAlpha forwardAlpha
  rw [div_div]
  ring

theorem rates (hd : threshold ≤ d) :
    0 < originalAlpha d ∧ originalAlpha d < improvedAlpha d ∧ improvedAlpha d < 1 := by
  rw [original_eq, improved_eq]
  exact ⟨alpha_positive hd, by linarith only [alpha_positive hd], ReviewSlide.alpha_strict hd⟩

/-- SM 914. For either value of a₀ the quotient a₀/α is 12 log d. -/
theorem correction_weight (hd : threshold ≤ d) {a₀ : ℝ} (ha : 0 < a₀) :
    exp (-a₀ / (a₀ / (12 * log (d:ℝ)))) = ((d:ℝ)^12)⁻¹ := by
  have := depth_large hd
  have hp : 0 < (d:ℝ) := by positivity
  rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, neg_div, div_self ha.ne',
    mul_neg_one, exp_neg, show (12:ℝ) = (↑(12:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log hp]

/-- SM 1471. Use the manuscript's k/18 disagreement estimate directly.
Only a changed endpoint can receive a charge, so there are at most four
charges per update. The integer inequality avoids rounding k/72 down. -/
theorem reverse_updates {k : ℕ} (hk : k ≤ d)
    (path : Fin (d/2/4) → StrictMarkedSweep d k)
    (hcopy : ∀ j, Copies (path j).g (path j).edge (path j).state) :
    (d/2/4)*k ≤ 72 * ∑ j, strictUpdates (path j) := by
  have h (j : Fin (d/2/4)) : k ≤ 72 * strictUpdates (path j) := by
    have hu := strict_many_bad_edges (path j).rect (path j).closed (path j).all
      (path j).black (path j).white (by omega)
    have hm := four_charges (path j).sweep (hcopy j)
    unfold strictUpdates
    omega
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] using
    sum_le_sum (s := univ) (fun j _ => h j)

/-- The original, slower rate already bounds the area remainder by C/d.
The estimate uses the full number of complete cycles after the midpoint. -/
theorem original_remainder (hd : threshold ≤ d) (hs : 9*K^2 ≤ d)
    (hv : V ≤ (120*d*K)^2) :
    (V:ℝ) * exp (-originalAlpha d * (cycles d:ℝ)) ≤ 28800 / (d:ℝ) := by
  have := depth_large hd
  have hp : 0 < (d:ℝ) := by positivity
  have hv' : (V:ℝ) ≤ 28800 * (d:ℝ)^3 :=
    (show (V:ℝ) ≤ (120*d*K:ℝ)^2 by exact_mod_cast hv).trans (ReviewSlide.geometry_scale hd hs)
  rw [original_eq, cycles]
  refine (mul_le_mul_of_nonneg_left (ReviewWhole.exponential_decay hd le_rfl)
    (Nat.cast_nonneg (α := ℝ) V)).trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right hv' hp.le]

/-- Uniform bounds for the polynomial correction and both exponential
remainders. The V2 theorem supplies the correction and the improved term. -/
theorem remainders (hd : threshold ≤ d) (hs : 9*K^2 ≤ d)
    (hv : V ≤ (120*d*K)^2) :
    (V:ℝ) * ((d:ℝ)^12)⁻¹ ≤ 28800 / (d:ℝ) ∧
    (V:ℝ) * exp (-originalAlpha d * (cycles d:ℝ)) ≤ 28800 / (d:ℝ) ∧
    (V:ℝ) * exp (-improvedAlpha d * (cycles d:ℝ)) ≤ 28800 / (d:ℝ) := by
  obtain ⟨hp, he⟩ := ReviewWhole.remainders hd hs hv
  exact ⟨hp, original_remainder hd hs hv, he⟩

/-- A single depth threshold controls both versions for all admissible K
and all volumes V, even if the pattern varies with the depth. -/
theorem uniform_vanishing {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K V : ℕ, 9*K^2 ≤ d → V ≤ (120*d*K)^2 →
      (V:ℝ) * ((d:ℝ)^12)⁻¹ < ε ∧
      (V:ℝ) * exp (-originalAlpha d * (cycles d:ℝ)) < ε ∧
      (V:ℝ) * exp (-improvedAlpha d * (cycles d:ℝ)) < ε := by
  have ht : Tendsto (fun d : ℕ => 28800 / (d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop threshold, ht.eventually (gt_mem_nhds hε)]
    with d hd hsmall K V hs hv
  obtain ⟨hp, ho, hi⟩ := remainders hd hs hv
  exact ⟨hp.trans_lt hsmall, ho.trans_lt hsmall, hi.trans_lt hsmall⟩

/-- SM 1474 for the actual physical sites and occupied cells of a rectangle.
The lattice side length L and the rectangle may be chosen after the depth. -/
theorem boxes {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ L K : ℕ, 1 ≤ K → 9*K^2 ≤ d → 1 ≤ ReviewSlide.count L d K →
      ∀ B : Box L d K, B.k ≤ 9*K^2 ∧ B.k ≤ d ∧
        (B.sites.card:ℝ) * ((d:ℝ)^12)⁻¹ < ε ∧
        (B.sites.card:ℝ) * exp (-originalAlpha d * (cycles d:ℝ)) < ε ∧
        (B.sites.card:ℝ) * exp (-improvedAlpha d * (cycles d:ℝ)) < ε := by
  obtain ⟨D, hD⟩ := uniform_vanishing hε
  filter_upwards [eventually_ge_atTop threshold, eventually_ge_atTop D]
    with d hd hd' L K hK hs hN B
  have hk : B.k ≤ 9*K^2 := (card_le_card B.sub).trans B.cells_size
  have hv := B.sites_size (ReviewSlide.regime hd hK hs hN)
  exact ⟨hk, hk.trans hs, hD d hd' K B.sites.card hs hv⟩

/-- Sequential formulation of the two o(1) claims. The width and volume
can vary along any sequence of depths tending to infinity. -/
theorem tendsto_remainders {t w n : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (hs : ∀ᶠ i in atTop, 9*(w i)^2 ≤ t i)
    (hv : ∀ᶠ i in atTop, n i ≤ (120*t i*w i)^2) :
    Tendsto (fun i => (n i:ℝ) * ((t i:ℝ)^12)⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun i => (n i:ℝ) * exp (-originalAlpha (t i) * (cycles (t i):ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun i => (n i:ℝ) * exp (-improvedAlpha (t i) * (cycles (t i):ℝ))) atTop (𝓝 0) := by
  have hu : Tendsto (fun i => 28800 / (t i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  have hb := (ht.eventually (eventually_ge_atTop threshold)).and (hs.and hv)
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [hb] with i hi
    obtain ⟨hp, ho, he⟩ := remainders hi.1 hi.2.1 hi.2.2
    assumption

section FourthRoot

open Paper.CoarseGrid (K_of_d)
open Paper.CycleCircuit.Local (log_large log_upper)

/-- SM 942. The area exponent for the original charging rule is half of
V2's improved exponent d/(3840 log d). -/
theorem fourth_area_bound (hd : threshold ≤ d) (hv : V ≤ (120*d*K_of_d d)^2) :
    exp (-originalAlpha d * (cycles d:ℝ)) * ((V:ℝ) * log (4/3)) ≤
      57600 * (d:ℝ)^(5/2:ℝ) * exp (-(d:ℝ)/(7680 * log (d:ℝ))) := by
  have := depth_large hd
  have hp : 0 < (d:ℝ) := by positivity
  have he : -(originalAlpha d) * (cycles d:ℝ) ≤ -(d:ℝ)/(7680 * log (d:ℝ)) := by
    have h := ReviewSlide.exponent_ge hd
    rw [original_eq, cycles]
    rw [show -(d:ℝ)/(7680 * log (d:ℝ)) = -ReviewSlide.areaExponent d / 2 by
      unfold ReviewSlide.areaExponent
      ring]
    linarith only [h]
  have hpow : (d:ℝ)^(5/2:ℝ) = (d:ℝ)^2 * √(d:ℝ) := by
    rw [show (5:ℝ)/2 = (↑(2:ℕ):ℝ) + 1/2 by norm_num, Real.rpow_add hp,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hv' : (V:ℝ) ≤ (120*d*K_of_d d:ℝ)^2 := by exact_mod_cast hv
  have hu : (V:ℝ) * log (4/3) ≤ 57600 * (d:ℝ)^(5/2:ℝ) := by
    rw [hpow]
    linarith only [hv', mul_le_mul_of_nonneg_left log_upper (Nat.cast_nonneg (α := ℝ) V),
      mul_le_mul_of_nonneg_left (ReviewWhole.quarter_width hd) (sq_nonneg (d:ℝ))]
  rw [mul_comm (exp _)]
  exact mul_le_mul hu (exp_le_exp.mpr he) (exp_pos _).le (by positivity)

/-- The logarithm of the original fourth-root majorant tends to −∞.
This also retains the constant 57600 in the majorant. -/
theorem fourth_area_log_limit :
    Tendsto (fun d : ℕ => log (57600 * (d:ℝ)^(5/2:ℝ) *
      exp (-(d:ℝ)/(7680 * log (d:ℝ))))) atTop atBot := by
  have ht : Tendsto (fun d : ℕ => log (d:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atBot.mpr fun C => ?_
  filter_upwards [eventually_ge_atTop threshold,
    ht.eventually (eventually_ge_atTop (log 57600 - C))] with d hd hc
  have := depth_large hd
  have hp : 0 < (d:ℝ) := by positivity
  have hl : 0 < log (d:ℝ) := by linarith only [log_large hd]
  have he : 4*log (d:ℝ) ≤ (d:ℝ)/(7680 * log (d:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ReviewSlide.log_cube hd, sq_nonneg (log (d:ℝ)),
      mul_le_mul_of_nonneg_right (log_large hd) (sq_nonneg (log (d:ℝ)))]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hp, log_exp, neg_div]
  linarith only [hc, hl, he]

end FourthRoot

end
end Paper.ArxivLocalScale
