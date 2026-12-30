import Paper.SquareFarBias

/-!
# From single-bit bias to exponentially small overlap

Marginalization contracts total variation. On a product marginal, the
Bhattacharyya coefficient factors into binary coefficients. Its integral
factors separately by disjointness of the gate indices.
-/
set_option autoImplicit false

namespace Paper.SquareFar
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.SpecialUnitary Paper.Sampler
noncomputable section

/-- Affinity with a fair bit as a function of the zero probability. -/
def affinity (p : ℝ) := Real.sqrt (p * (1/2)) + Real.sqrt ((1-p) * (1/2))

theorem affinity_formula {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    affinity p = (Real.sqrt p + Real.sqrt (1-p)) / Real.sqrt 2 := by
  rw [affinity, Real.sqrt_mul hp, Real.sqrt_mul (sub_nonneg.mpr hp'),
    ← add_mul, Real.sqrt_div (by norm_num), Real.sqrt_one, ← mul_div_assoc, mul_one]

theorem affinity_nonneg (p : ℝ) : 0 ≤ affinity p := by unfold affinity; positivity

theorem continuous_affinity : Continuous affinity :=
  (continuous_id.mul continuous_const).sqrt.add
    ((continuous_const.sub continuous_id).mul continuous_const).sqrt

theorem affinity_sq {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    affinity p ^ 2 = 1/2 + Real.sqrt (p * (1-p)) := by
  rw [affinity_formula hp hp', div_pow, Real.sq_sqrt (by norm_num),
    add_sq, Real.sq_sqrt hp, Real.sq_sqrt (sub_nonneg.mpr hp'), Real.sqrt_mul hp]
  ring

theorem affinity_antitone {p q : ℝ} (hp : 1/2 ≤ p) (h : p ≤ q) (hq : q ≤ 1) :
    affinity q ≤ affinity p := by
  have hb : q * (1-q) ≤ p * (1-p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ p + q - 1 by linarith)]
  have hs : affinity q ^ 2 ≤ affinity p ^ 2 := by
    rw [affinity_sq (by linarith) hq, affinity_sq (by linarith) (h.trans hq)]
    exact add_le_add le_rfl (Real.sqrt_le_sqrt hb)
  nlinarith [affinity_nonneg p]

theorem affinity_le_one {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    affinity p ≤ 1 := by
  have h : Real.sqrt (p * (1-p)) ≤ 1/2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (p - 1/2)]⟩
  nlinarith [affinity_sq hp hp']

theorem affinity_three_quarters_lt : affinity (3/4) < 1 := by
  have h : Real.sqrt ((3/4) * (1 - (3/4))) < 1/2 :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  nlinarith [affinity_sq (p := 3/4) (by norm_num) (by norm_num)]

theorem tv_overlap {X : Type} [Fintype X] {p q : X → ℝ}
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1) :
    1 - tv p q = ∑ x, min (p x) (q x) := by
  have ht (x : X) : |p x - q x| = p x + q x - 2 * min (p x) (q x) := by
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [tv, ht]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hp, hq]
  ring

theorem tv_upper {X : Type} [Fintype X] {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hq : ∀ x, 0 ≤ q x) (ht : ∑ x, q x = 1) : tv p q ≤ 1 := by
  rw [← sub_nonneg, tv_overlap hs ht]
  exact sum_nonneg fun x _ => le_min (hp x) (hq x)

theorem min_le_sqrt_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    min p q ≤ Real.sqrt (p * q) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hp hq) hp

private lemma sqrt_product {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, Real.sqrt_mul (hf i), ih, prod_insert hi]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The exact square-root affinity factorization in S8, including
the two ways to sum over a binary string. -/
theorem product_affinity {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (T : Finset V) (hf : ∀ z, marginalDist p T z = ∏ i : ↥T, single p i.val (z i)) :
    let F := fun (i : ↥T) (b : Bool) => Real.sqrt (single p i.val b * (1/2))
    (∑ z, Real.sqrt (marginalDist p T z * uniform ↥T z)) =
        (∑ z : ↥T → Bool, ∏ i : ↥T, F i (z i)) ∧
    (∑ z : ↥T → Bool, ∏ i : ↥T, F i (z i)) = ∏ i : ↥T, ∑ b, F i b := by
  intro F
  refine ⟨sum_congr rfl ?_, (Fintype.prod_sum F).symm⟩
  intro z _
  rw [hf, uniform, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact sqrt_product univ (fun i : ↥T => single p i.val (z i) * (1/2))
    (fun i => mul_nonneg (single_nonneg hp i.val _) (by norm_num))

/-- Total overlap of a product marginal against the uniform law. -/
theorem product_overlap {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (T : Finset V)
    (hf : ∀ z, marginalDist p T z = ∏ i : ↥T, single p i.val (z i)) :
    1 - tv p (uniform V) ≤ ∏ i ∈ T, affinity (single p i false) := by
  have htv := marginal_tv p (uniform V) T
  rw [marginal_uniform] at htv
  apply (sub_le_sub_left htv 1).trans
  rw [tv_overlap (marginal_sum hs T) (uniform_sum _)]
  let F (i : ↥T) (b : Bool) := Real.sqrt (single p i.val b * (1/2))
  have he (i : ↥T) : ∑ b, F i b = affinity (single p i.val false) := by
    have h := single_sum hs i.val
    rw [Fintype.sum_bool] at h
    rw [Fintype.sum_bool, add_comm, affinity, show 1 - single p i.val false =
      single p i.val true by linarith]
  rw [← prod_coe_sort T (fun i => affinity (single p i false))]
  simp_rw [← he]
  obtain ⟨h₁,h₂⟩ := product_affinity hp T hf
  apply le_trans _ (h₁.trans h₂).le
  apply sum_le_sum
  intro z _
  have ht : 0 ≤ marginalDist p T z := by
    rw [hf]
    exact prod_nonneg fun i _ => single_nonneg hp i.val _
  exact min_le_sqrt_mul ht (show 0 ≤ uniform ↥T z by unfold uniform; positivity)

def gap (d : ℕ) := biasProbability d * (1 - affinity (3/4))

theorem gap_pos (d : ℕ) : 0 < gap d :=
  mul_pos (biasProbability_pos d) (sub_pos.mpr affinity_three_quarters_lt)

theorem gap_le_one (d : ℕ) : gap d ≤ 1 :=
  (mul_le_of_le_one_right (biasProbability_pos d).le
    (sub_le_self _ (affinity_nonneg _))).trans (biasProbability_le_one d)

/-- The binary overlap is strictly decreasing from the fair bit to certainty. -/
theorem affinity_strictAnti : StrictAntiOn affinity (Set.Icc (1/2:ℝ) 1) := by
  intro p hp q hq h
  have he : q * (1-q) < p * (1-p) := by
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < p+q-1 by linarith [hp.1])]
  have hs : affinity q ^ 2 < affinity p ^ 2 := by
    rw [affinity_sq (by linarith [hq.1]) hq.2, affinity_sq (by linarith [hp.1]) hp.2]
    exact add_lt_add_left (Real.sqrt_lt_sqrt
      (mul_nonneg (by linarith [hq.1]) (sub_nonneg.mpr hq.2)) he) _
  nlinarith [affinity_nonneg p, affinity_nonneg q]

namespace Scheduled
variable {σ : ℕ → Fin 4}

variable {L d : ℕ}

/-- A circuit's complete noisy-vs-uniform total variation distance. -/
def distance (σ : ℕ → Fin 4) (L d : ℕ) (γ : ℝ) (U : Ensemble σ L d) : ℝ :=
  tv (depol γ (CycleCircuit.born σ L d (embed U))) (uniform (Site L))

theorem distance_eq_noisyBorn {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (U : Ensemble σ L d) :
    distance σ L d γ U =
      tv (Paper.ChannelsConcrete.noisyBorn
        (Paper.ChannelsConcrete.depolarizingChannel γ h0 h1) (CycleCircuit.state σ L d (embed U)))
        (uniform (Site L)) := by
  rw [noisyBorn_depolarizing]
  rfl

theorem distance_le_one {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (U : Ensemble σ L d) :
    distance σ L d γ U ≤ 1 :=
  tv_upper (depol_nonneg h0 h1 (CycleCircuit.born_nonneg σ L d (embed U)))
    (depol_sum γ (CycleCircuit.born_sum σ L d (embed U)))
    (fun _ => by unfold uniform; positivity) (uniform_sum _)

theorem continuous_distance (σ : ℕ → Fin 4) (L d : ℕ) (γ : ℝ) : Continuous (distance σ L d γ) := by
  have he : Continuous (embed (ι := CycleCircuit.Index σ L d)) :=
    continuous_pi fun k => continuous_subtype_val.comp (continuous_apply k)
  unfold distance tv depol push
  refine Continuous.div_const (continuous_finset_sum _ fun x _ => ?_) _
  exact ((continuous_finset_sum _ fun y _ =>
    ((CycleCircuit.born_continuous σ L d y).comp he).mul continuous_const).sub continuous_const).abs

theorem distance_integrable (σ : ℕ → Fin 4) (L d : ℕ) (γ : ℝ) :
    Integrable (distance σ L d γ) (productHaar (CycleCircuit.Index σ L d)) :=
  (continuous_distance σ L d γ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem separated_overlap {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {J : Finset (Site L)} (hj : Separated d J) (U : Ensemble σ L d) :
    1 - distance σ L d γ U ≤ ∏ i ∈ J, affinity (zeroProb σ d γ i U) :=
  product_overlap (depol_nonneg h0 h1 (CycleCircuit.born_nonneg σ L d (embed U)))
    (depol_sum γ (CycleCircuit.born_sum σ L d (embed U))) J
    (separated_noisy_marginal γ (embed U) hj)

theorem zeroProb_bounds {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (i : Site L)
    (U : Ensemble σ L d) : 0 ≤ zeroProb σ d γ i U ∧ zeroProb σ d γ i U ≤ 1 := by
  have hn := single_nonneg (depol_nonneg h0 h1 (CycleCircuit.born_nonneg σ L d (embed U))) i
  have hs := single_sum (depol_sum γ (CycleCircuit.born_sum σ L d (embed U))) i
  rw [Fintype.sum_bool] at hs
  exact ⟨hn false, by unfold zeroProb; linarith [hn true]⟩

theorem mean_affinity (σ : ℕ → Fin 4) {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ 1/3) (d : ℕ) (i : Site L) :
    (∫ U, affinity (zeroProb σ d γ i U) ∂productHaar (CycleCircuit.Index σ L d)) ≤ 1 - gap d := by
  let E := {U | 3/4 ≤ zeroProb σ d γ i U}
  let c := 1 - affinity (3/4)
  let μ := productHaar (CycleCircuit.Index σ L d)
  have he : MeasurableSet E := measurableSet_le measurable_const
    (continuous_zeroProb _ _ _ _).measurable
  have hE : Integrable (E.indicator (fun _ => c)) μ :=
    (integrable_const c).indicator he
  have hf : Integrable (fun U => affinity (zeroProb σ d γ i U)) μ :=
    (continuous_affinity.comp (continuous_zeroProb _ _ _ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ U, 1 - E.indicator (fun _ => c) U ∂μ := by
      refine integral_mono hf ((integrable_const 1).sub hE) fun U => ?_
      obtain ⟨hp,hp'⟩ := zeroProb_bounds h0 (by linarith) i U
      by_cases hu : U ∈ E
      · rw [Set.indicator_of_mem hu]
        have ha := affinity_antitone (p := 3/4) (by norm_num) hu hp'
        unfold c
        linarith
      · rw [Set.indicator_of_not_mem hu, sub_zero]
        exact affinity_le_one hp hp'
    _ = 1 - μ.real E * c := by
      rw [integral_sub (integrable_const _) hE, integral_const, measureReal_univ_eq_one,
        one_smul, integral_indicator_const _ he, smul_eq_mul]
    _ ≤ 1 - gap d := sub_le_sub_left
      (mul_le_mul_of_nonneg_right (zeroProb_lower σ hγ d i)
        (sub_nonneg.mpr affinity_three_quarters_lt.le)) _

theorem mean_overlap_prod (σ : ℕ → Fin 4) (γ : ℝ) {J : Finset (Site L)} (hj : Separated d J) :
    (∫ U, ∏ i ∈ J, affinity (zeroProb σ d γ i U) ∂productHaar (CycleCircuit.Index σ L d)) =
      ∏ i ∈ J, ∫ U, affinity (zeroProb σ d γ i U) ∂productHaar (CycleCircuit.Index σ L d) := by
  apply integral_prod_local haarSU4 (keys σ d) (fun i U => affinity (zeroProb σ d γ i U))
  · intro i hi j hj' hne
    exact keys_disjoint (hj i hi j hj' hne)
  · intro i _ U W h
    exact congrArg affinity (zeroProb_local σ d γ i U W h)

/-- The mean of the full TV distance, taken only after comparing each circuit. -/
def meanTV (σ : ℕ → Fin 4) (L d : ℕ) (γ : ℝ) := ∫ U, distance σ L d γ U ∂productHaar (CycleCircuit.Index σ L d)

theorem mean_overlap_le (σ : ℕ → Fin 4) {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ 1)
    {J : Finset (Site L)} (hj : Separated d J) :
    1 - meanTV σ L d γ ≤ ∏ i ∈ J, ∫ U, affinity (zeroProb σ d γ i U) ∂productHaar (CycleCircuit.Index σ L d) := by
  let μ := productHaar (CycleCircuit.Index σ L d)
  have hp : Integrable (fun U => ∏ i ∈ J, affinity (zeroProb σ d γ i U)) μ :=
    (continuous_finset_prod _ fun i _ =>
      continuous_affinity.comp (continuous_zeroProb σ d γ i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ U, 1 - distance σ L d γ U ∂μ := by
      rw [integral_sub (integrable_const _) (distance_integrable σ L d γ),
        integral_const, measureReal_univ_eq_one, one_smul]
      rfl
    _ ≤ ∫ U, ∏ i ∈ J, affinity (zeroProb σ d γ i U) ∂μ :=
      integral_mono ((integrable_const 1).sub (distance_integrable σ L d γ))
        hp (separated_overlap h0 hγ hj)
    _ = _ := mean_overlap_prod σ γ hj

theorem mean_overlap (σ : ℕ → Fin 4) {γ : ℝ} (h0 : 0 ≤ γ) (hγ : γ ≤ 1/3)
    {J : Finset (Site L)} (hj : Separated d J) :
    1 - meanTV σ L d γ ≤ (1 - gap d) ^ J.card := by
  calc
    _ ≤ _ := mean_overlap_le σ h0 (show γ ≤ 1 by linarith) hj
    _ ≤ _ := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => integral_nonneg fun _ => affinity_nonneg _)
        (fun i _ => mean_affinity σ h0 hγ d i)

end Scheduled

abbrev meanTV := Scheduled.meanTV CycleCircuit.standard

end
end Paper.SquareFar
