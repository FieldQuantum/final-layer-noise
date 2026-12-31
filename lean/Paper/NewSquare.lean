import Paper.SquareFarContrast
import Paper.RouteInterior
import Paper.GroupAssemblyOutput

/-!
# S8. Uniform and window sampling on the same square circuit

Choose a logarithmic window coefficient from the depth before specifying
the loss sequence. Vanishing per-site rate and divergent mean loss suffice.
In particular, the loss coefficient need not exceed the window coefficient.
The sliding law here uses exact conditional probabilities.
-/
set_option autoImplicit false

namespace Paper.NewSquare
open Filter Topology MeasureTheory Real FinalLayer
open scoped Paper.SquareFar
open Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.SquareFar (logWindow logWindow_short log_tail)
open Paper.SquareFar.Scheduled (distance meanTV Ensemble)
noncomputable section

variable {σ : ℕ → Fin 4} {d L w : ℕ} {K c C : ℝ}

def sliding (σ : ℕ → Fin 4) (L d w : ℕ) (g : Set.Icc (0:ℝ) 1)
    (U : Ensemble σ L d) : ℝ :=
  tv (noisyBorn (depolarizingChannel g g.property.1 g.property.2)
        (state σ L d (embed U)))
     (GroupAssembly.fillLaw w g (1/2) (born σ L d (embed U)))

def meanSliding (σ : ℕ → Fin 4) (L d w : ℕ) (g : Set.Icc (0:ℝ) 1) : ℝ :=
  ∫ U, sliding σ L d w g U ∂productHaar (Index σ L d)

def failure (σ : ℕ → Fin 4) (L d w : ℕ) (g : Set.Icc (0:ℝ) 1) (t : ℝ) : ℝ :=
  (productHaar (Index σ L d)).real
    {U | distance σ L d g U ≤ 1-t ∨ t ≤ sliding σ L d w g U}

theorem failure_measurable (σ : ℕ → Fin 4) (L d w : ℕ) (g : Set.Icc (0:ℝ) 1) (t : ℝ) :
    MeasurableSet {U | distance σ L d g U ≤ 1-t ∨ t ≤ sliding σ L d w g U} := by
  have hm : Measurable (sliding σ L d w g) := by
    have he := SpecialUnitary.measurable_embed (ι := Index σ L d)
    unfold sliding
    simp only [SquareFar.noisyBorn_depolarizing]
    unfold tv
    refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
    have hp : Measurable (fun U => SquareFar.depol g (born σ L d U) x) :=
      Finset.measurable_sum _ fun y _ => (born_continuous σ L d y).measurable.mul measurable_const
    have hs : Measurable (fun U => GroupAssembly.fillLaw w g (1/2) (born σ L d U) x) :=
      Finset.measurable_sum _ fun S _ => measurable_const.mul (Finset.measurable_sum _ fun z _ =>
        (measurable_rowSampler (Finset.univ \ S) w z).mul measurable_const)
    exact continuous_abs.measurable.comp ((hp.sub hs).comp he)
  exact (measurableSet_le (SquareFar.Scheduled.continuous_distance σ L d g).measurable
    measurable_const).union (measurableSet_le measurable_const hm)

/-- At every depth the chance of missing the exponentially small gap
from maximal TV is itself exponentially small, including at zero noise. -/
theorem uniform_tail (σ : ℕ → Fin 4) (L d : ℕ) (g : Set.Icc (0:ℝ) 1) (hg : (g:ℝ) ≤ 1/3) :
    let q := exp (-SquareFar.decay d * (L:ℝ)^2 / 2)
    (productHaar (Index σ L d)).real {U | distance σ L d g U ≤ 1-q} ≤ q := by
  intro q
  have hi := SquareFar.Scheduled.distance_integrable σ L d g
  have hf : Integrable (fun U => 1 - distance σ L d g U) (productHaar (Index σ L d)) :=
    (integrable_const 1).sub hi
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun U => sub_nonneg.mpr
      (SquareFar.Scheduled.distance_le_one g.property.1 g.property.2 U)) hf q
  rw [integral_sub (integrable_const 1) hi, integral_const, measureReal_univ_eq_one, one_smul] at hm
  have hx : q * q = exp (-SquareFar.decay d * (L:ℝ)^2) := by
    unfold q
    rw [← exp_add, add_halves]
  refine le_of_mul_le_mul_left ?_ (show 0 < q from exp_pos _)
  rw [hx]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (show 0 < q from exp_pos _).le).trans
    (hm.trans ?_)
  · intro U hU
    change distance σ L d g U ≤ 1-q at hU
    exact le_sub_comm.mp hU
  · exact sub_le_comm.mp (SquareFar.Scheduled.far_uniform_finite σ L d g.property.1 hg)

/-- Both samplers are scored on the same Haar draw. No independence of the
two errors is required. -/
theorem joint_tail (h : GroupAssembly.Scale σ d C c) (hL : 1 ≤ L) (hw : w ≤ L/4)
    (g : Set.Icc (0:ℝ) 1) {t : ℝ} (ht : 0 < t) :
    failure σ L d w g t ≤ (1 - meanTV σ L d g + meanSliding σ L d w g) / t := by
  let μ := productHaar (Index σ L d)
  let f := fun U => 1 - distance σ L d g U + sliding σ L d w g U
  have hi : Integrable (distance σ L d g) μ := SquareFar.Scheduled.distance_integrable σ L d g
  have hk : Integrable (fun U => 1 - distance σ L d g U) μ := (integrable_const 1).sub hi
  have hj : Integrable (sliding σ L d w g) μ :=
    (h.depolarized hL hw g.property.1 g.property.2).1
  have hf : Integrable f μ := ((integrable_const 1).sub hi).add hj
  have hu (U : Ensemble σ L d) : distance σ L d g U ≤ 1 :=
    SquareFar.Scheduled.distance_le_one g.property.1 g.property.2 U
  have hs (U : Ensemble σ L d) : 0 ≤ sliding σ L d w g U := by
    unfold sliding tv
    positivity
  have hnn : 0 ≤ᵐ[μ] f :=
    Eventually.of_forall fun U => add_nonneg (sub_nonneg.mpr (hu U)) (hs U)
  have hsub : failure σ L d w g t ≤ μ.real {U | t ≤ f U} := by
    refine measureReal_mono ?_
    intro U hU
    change t ≤ 1 - distance σ L d g U + sliding σ L d w g U
    rcases hU with hU | hU
    · linarith [hs U]
    · linarith [hu U]
  rw [le_div_iff₀ ht, mul_comm]
  refine (mul_le_mul_of_nonneg_left hsub ht.le).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg hnn hf t).trans_eq ?_
  change (∫ U, 1 - distance σ L d g U + sliding σ L d w g U ∂μ) = _
  rw [integral_add hk hj, integral_sub (integrable_const 1) hi,
    integral_const, measureReal_univ_eq_one, one_smul]
  rfl

/-- The two terms in the sharp TV bound can be controlled independently. -/
theorem window_bound (h : GroupAssembly.Scale σ d C c) (hK : 2/c ≤ K) (hL : 1 ≤ L)
    (hw : logWindow K L ≤ L/4) (g : Set.Icc (0:ℝ) 1) :
    meanSliding σ L d (logWindow K L) g ≤
      C * ((↑(L*L):ℝ)⁻¹ + exp (-c * (↑(L*L) * (g:ℝ)))) := by
  have hn : 1 ≤ L*L := Nat.mul_pos hL hL
  have hp : (0:ℝ) < ↑(L*L) := Nat.cast_pos.mpr hn
  have hx : K * log (↑(L*L):ℝ) ≤ logWindow K L := Nat.le_ceil _
  refine (h.depolarized hL hw g.property.1 g.property.2).2.trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (zero_le_one.trans h.large)
  refine (mul_le_mul_of_nonneg_left (log_tail h.pos hK hn hx) hp.le).trans_eq ?_
  rw [sq, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

variable {S : ℕ → ℕ → Fin 4} {r : ℕ → Set.Icc (0:ℝ) 1}

/-- Width validity, both mean errors, and a simultaneous probability bound. -/
def Separation (S : ℕ → ℕ → Fin 4) (d : ℕ) (K : ℝ) (r : ℕ → Set.Icc (0:ℝ) 1) : Prop :=
  (∀ᶠ L : ℕ in atTop, 1 ≤ logWindow K L ∧ logWindow K L ≤ L/4) ∧
  Tendsto (fun L : ℕ => meanTV (S L) L d (r (L*L))) atTop (𝓝 1) ∧
  Tendsto (fun L : ℕ => meanSliding (S L) L d (logWindow K L) (r (L*L))) atTop (𝓝 0) ∧
  ∀ t : ℝ, 0 < t →
    Tendsto (fun L : ℕ => failure (S L) L d (logWindow K L) (r (L*L)) t) atTop (𝓝 0)

theorem separation_of_scale (h : ∀ L, GroupAssembly.Scale (S L) d C c)
    (hK : 2/c ≤ K) (hz : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    (hr : Tendsto (fun n : ℕ => (n:ℝ) * (r n : ℝ)) atTop atTop) :
    Separation S d K r := by
  have hc := (h 0).pos
  have hk : 0 < K := (div_pos (by norm_num : (0:ℝ) < 2) hc).trans_le hK
  have hL : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using (tendsto_pow_atTop (by decide : 2 ≠ 0) :
      Tendsto (fun L : ℕ => L^2) atTop atTop)
  have hn : Tendsto (fun L : ℕ => (↑(L*L):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hL
  have hw := logWindow_short hk.le
  have hu : Tendsto (fun L : ℕ => meanTV (S L) L d (r (L*L))) atTop (𝓝 1) := by
    simpa only [sq] using RouteInterior.meanTV_limit d S (fun n => (r n : ℝ))
      (Eventually.of_forall fun n => (r n).property.1) hz
  have he : Tendsto (fun L : ℕ => exp (-c * (↑(L*L) * (r (L*L) : ℝ)))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((hr.comp hL).const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have hb : Tendsto (fun L : ℕ => C * ((↑(L*L) : ℝ)⁻¹ +
      exp (-c * (↑(L*L) * (r (L*L) : ℝ))))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hn.inv_tendsto_atTop.add he).const_mul C
  have hs : Tendsto (fun L : ℕ => meanSliding (S L) L d (logWindow K L) (r (L*L)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
    · exact Eventually.of_forall fun L => integral_nonneg fun U => by
        unfold sliding tv
        positivity
    · filter_upwards [eventually_ge_atTop 1,hw] with L hl hw'
      exact window_bound (h L) hK hl hw' _
  refine ⟨?_,hu,hs,?_⟩
  · filter_upwards [tendsto_atTop.mp hn 2,hw] with L hl hw'
    refine ⟨?_,hw'⟩
    exact Nat.ceil_pos.mpr (mul_pos hk (log_pos (by linarith : 1 < (↑(L*L):ℝ))))
  · intro t ht
    have hm : Tendsto (fun L : ℕ =>
        (1 - meanTV (S L) L d (r (L*L)) + meanSliding (S L) L d (logWindow K L) (r (L*L))) / t)
        atTop (𝓝 0) := by
      simpa only [sub_self, add_zero, zero_div] using ((hu.const_sub 1).add hs).div_const t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
      (Eventually.of_forall fun L => measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1,hw] with L hl hw'
    exact joint_tail (h L) hl hw' _ ht

/-- One window coefficient for the whole depth class. Schedules may vary
with side length and the rates need not be monotone. -/
theorem divergent_budget (hd : 550 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : ℕ → ℕ → Fin 4), (∀ L, Cyclic (S L)) →
      ∀ r : ℕ → Set.Icc (0:ℝ) 1,
      Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => (n:ℝ) * (r n : ℝ)) atTop atTop → Separation S d K r := by
  obtain ⟨C,c,_,hc,h⟩ := LiteralScale.uniform_scale hd
  exact ⟨2/c, div_pos (by norm_num) hc, fun _ hS _ =>
    separation_of_scale (fun L => h (hS L)) le_rfl⟩

/-- In the rate regime of S8 even arbitrarily small fixed positive lower
coefficients suffice for vanishing error. This does not prescribe a decay
exponent or a finite-precision cost at a specified inverse power. -/
theorem logarithmic_budget (hd : 550 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (S : ℕ → ℕ → Fin 4), (∀ L, Cyclic (S L)) →
      ∀ (r : ℕ → Set.Icc (0:ℝ) 1) (a b : ℝ), 0 < a →
        (∀ᶠ n : ℕ in atTop, a * (log n / n) ≤ (r n : ℝ) ∧ (r n : ℝ) ≤ b * (log n / n)) →
        Separation S d K r := by
  obtain ⟨K,hK,H⟩ := divergent_budget hd
  refine ⟨K,hK,?_⟩
  intro S hS r a b ha hr
  apply H S hS
  · have hb : Tendsto (fun n : ℕ => b * (log n / n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using SquareFar.log_over_n.const_mul b
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun n => (r n).property.1) (hr.mono fun _ h => h.2)
  · have hl : Tendsto (fun n : ℕ => a * log n) atTop atTop :=
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
    refine tendsto_atTop_mono' atTop ?_ hl
    filter_upwards [hr,eventually_ge_atTop 1] with n h hn
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    rw [mul_comm (n:ℝ), ← div_le_iff₀ hp, mul_div_assoc]
    exact h.1

end
end Paper.NewSquare
