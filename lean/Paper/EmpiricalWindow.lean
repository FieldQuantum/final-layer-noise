import Paper.EmpiricalTV

/-!
# SM S10. Bit prediction errors and the conditional TV bound

The bit convention, conditioning on retained outcomes, residual projection
and sampling laws are related directly to Paper.Sampler. An omitted target
contributes zero even though the denominator for a row mean is unchanged.
-/

set_option autoImplicit false
namespace Paper.Empirical

open Finset FinalLayer Paper.ObservableMean Paper.Circuit Paper.Sampler Paper.MainTheorems
noncomputable section

section Finite

variable {V : Type} [DecidableEq V] [Fintype V] {P : (V → Bool) → ℝ}

/-- Restricting an ideal sample and drawing from its marginal yield exactly
the same mean for any statistic defined on the retained coordinates. -/
theorem marginal_mean (P : (V → Bool) → ℝ) (T : Finset V) (g : (↥T → Bool) → ℝ) :
    mean (marginalDist P T) g = mean P (fun x => g (Sampler.restrict T x)) := by
  unfold mean marginalDist marginalOn
  conv_rhs => rw [← sum_fiberwise univ (Sampler.restrict T)]
  refine sum_congr rfl fun z _ => ?_
  have hf : univ.filter (agreeOn T (pad T z)) =
      univ.filter (fun x => Sampler.restrict T x = z) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, agreeOn_pad_iff Subset.rfl,
      funext_iff, Sampler.restrict]
  rw [hf, sum_mul]
  exact sum_congr rfl fun x hx => by simp only [(mem_filter.mp hx).2]

/-- The numerical implementation predicts a one, while the spin convention
assigns +1 to zero. -/
theorem bit_spin (P : (V → Bool) → ℝ) (A : Finset V) (i : V) (x : V → Bool) :
    condSpinOn P A i x = 1 - 2 * condBitOn P A i x true := by
  simp only [condSpinOn, condBitOn, bit, ite_true]
  ring

theorem abs_bit_spin (P : (V → Bool) → ℝ) (A B : Finset V) (i : V) (x : V → Bool) :
    |condBitOn P A i x true - condBitOn P B i x true| =
      |condSpinOn P A i x - condSpinOn P B i x| / 2 := by
  rw [bit_spin, bit_spin, show 1 - 2 * condBitOn P A i x true -
    (1 - 2 * condBitOn P B i x true) =
    (-2) * (condBitOn P A i x true - condBitOn P B i x true) by ring, abs_mul]
  norm_num

/-- The determinant form used in the independent single-site computation.
The two a masses refine the two b masses. It is valid even at zero mass. -/
theorem residual_determinant {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    a₁ - (a₀ + a₁) * (if b₀ + b₁ = 0 then 1 / 2 else b₁ / (b₀ + b₁)) =
      (a₁ * b₀ - a₀ * b₁) / (b₀ + b₁) := by
  by_cases hz : b₀ + b₁ = 0
  · rw [if_pos hz, hz, div_zero]
    linarith
  · rw [if_neg hz]
    field_simp
    ring

def oneBit (b : Bool) : ℝ := if b then 1 else 0

/-- The mean residual on a conditioning fiber is zero, including empty
fibers. This is needed when centering the second bit in the covariance. -/
theorem bit_centered (P : (V → Bool) → ℝ) (hP : ∀ x, 0 ≤ P x)
    (A : Finset V) (i : V) (x : V → Bool) :
    (∑ y ∈ univ.filter (agreeOn A x),
      P y * (oneBit (y i) - condBitOn P A i x true)) = 0 := by
  let S := univ.filter (agreeOn A x)
  have hm : marginalOn P A x * condFalseOn P A i x =
      ∑ y ∈ S.filter (fun y => y i = false), P y := by
    unfold condFalseOn
    dsimp only
    by_cases hz : marginalOn P A x = 0
    · rw [hz, zero_mul]
      have he := (sum_eq_zero_iff_of_nonneg (fun y _ => hP y)).mp hz
      exact (sum_eq_zero (fun y hy => he y (mem_filter.mp hy).1)).symm
    · unfold S
      rw [if_neg hz, mul_div_cancel₀ _ hz, filter_filter]
  have he (y : V → Bool) :
      P y * (oneBit (y i) - condBitOn P A i x true) =
      P y * condFalseOn P A i x - (if y i = false then P y else 0) := by
    cases e : y i <;> simp [condBitOn, bit, oneBit]
    ring
  simp only [he, sum_sub_distrib, ← sum_mul, ← sum_filter]
  exact sub_eq_zero.mpr hm

def bitCov (P : (V → Bool) → ℝ) (A : Finset V) (i j : V) (x : V → Bool) : ℝ :=
  (∑ y ∈ univ.filter (agreeOn A x), P y *
    ((oneBit (y i) - condBitOn P A i x true) * (oneBit (y j) - condBitOn P A j x true))) /
      marginalOn P A x

theorem bit_covariance (hP : ∀ x, 0 ≤ P x) (A : Finset V) (i j : V) (x : V → Bool) :
    bitCov P A i j x = condCovOn P A i j x / 4 := by
  unfold bitCov condCovOn
  dsimp only
  by_cases hz : marginalOn P A x = 0
  · simp [hz]
  rw [if_neg hz]
  have he (y : V → Bool) : P y * ((signBit (y i) - condSpinOn P A i x) * signBit (y j)) =
      4 * (P y * ((oneBit (y i) - condBitOn P A i x true) *
        (oneBit (y j) - condBitOn P A j x true))) +
      P y * (oneBit (y i) - condBitOn P A i x true) *
        (4 * condBitOn P A j x true - 2) := by
    rw [bit_spin]
    cases e : y i <;> cases e' : y j <;> simp [oneBit, signBit] <;> ring
  simp only [he, sum_add_distrib, ← sum_mul, ← mul_sum, bit_centered P hP,
    zero_mul, add_zero]
  ring

/-- A residual defined with the predicted probability of a one. -/
def bitResidual (P : (V → Bool) → ℝ) (B Y : Finset V) (i : V)
    (b : ↥B → Bool) (y : ↥Y → Bool) : ℝ :=
  ∑ x ∈ univ.filter (fun z : V → Bool => agreeOn B (pad B b) z ∧ agreeOn Y (pad Y y) z),
    (oneBit (x i) - condBitOn P B i (pad B b) true) * P x

theorem bit_residual_eq (P : (V → Bool) → ℝ) (B Y : Finset V) (i : V)
    (b : ↥B → Bool) (y : ↥Y → Bool) :
    bitResidual P B Y i b y = -residualTable P B Y i b y / 2 := by
  unfold bitResidual residualTable
  rw [← sum_neg_distrib, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [bit_spin]
  cases e : x i <;> simp [oneBit, signBit] <;> ring

theorem bit_projection (P : (V → Bool) → ℝ) (B Y E : Finset V) (i : V) :
    residualNorm (sumOut E (bitResidual P B Y i)) =
      residualNorm (sumOut E (residualTable P B Y i)) / 2 := by
  unfold residualNorm sumOut
  simp_rw [bit_residual_eq, ← sum_div, sum_neg_distrib, abs_div, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), ← sum_div]

theorem bit_projection_mean (hP : ∀ x, 0 ≤ P x) {B Y : Finset V} (hBY : Disjoint B Y)
    (E : Finset V) (i : V) :
    residualNorm (sumOut E (bitResidual P B Y i)) =
      mean P (fun x => |condBitOn P (B ∪ (Y \ E)) i x true - condBitOn P B i x true|) := by
  rw [bit_projection]
  have he : sumOut E (residualTable P B Y i) = residualTable P B (Y \ E) i :=
    funext fun b => funext fun y => sumOut_residualTable P B Y E i b y
  rw [he, residualNorm_eq_prediction_diff hP (hBY.mono_right sdiff_subset) i]
  simp only [mean, abs_bit_spin, ← mul_div_assoc, ← sum_div]

end Finite

section Row

variable {L : ℕ} {p : (Site L → Bool) → ℝ}

/-- The numerical bit error, averaged over the true *retained* outcomes.
A missing target contributes zero, independently of the choice of fallback. -/
def bitError (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w : ℕ) (i : Site L) : ℝ :=
  if i ∈ T then mean (marginalDist p T) (fun z =>
    |condBitOn p (T ∩ pastOf i) i (pad T z) true -
      condBitOn p (retainedWindow T w i) i (pad T z) true|)
  else 0

theorem bit_error_eq (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    bitError p T w i = deltaSite p T w i / 2 := by
  unfold bitError deltaSite
  by_cases hi : i ∈ T
  · rw [if_pos hi, if_pos hi, marginal_mean, mean, sum_div]
    refine sum_congr rfl fun x _ => ?_
    have ha {A : Finset (Site L)} (h : A ⊆ T) :
        agreeOn A x (pad T (Sampler.restrict T x)) := by
      intro v hv
      simp [pad, Sampler.restrict, h hv]
    rw [← condBitOn_congr (ha inter_subset_left),
      ← condBitOn_congr (ha (show retainedWindow T w i ⊆ T from inter_subset_left)),
      abs_bit_spin, mul_div_assoc]
  · simp [hi]

/-- The sum bound is on the full retained law. No last-row averaging occurs. -/
theorem row_tv_bit_bound (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (T : Finset (Site L)) (w : ℕ) :
    tv (marginalDist p T) (rowSampler p T w) ≤ ∑ i ∈ T, bitError p T w i := by
  have he : (∑ i ∈ T, bitError p T w i) = ∑ i, bitError p T w i :=
    sum_subset (subset_univ _) (fun i _ hi => by simp [bitError, hi])
  rw [he]
  simp only [bit_error_eq, ← sum_div]
  exact rowSampler_tv_bound hp sp T w

/-- Direct connection of S9's proposal estimator to the concrete row sweep. -/
theorem row_likelihood (hp : ∀ x, 0 ≤ p x) (sp : ∑ x, p x = 1)
    (T : Finset (Site L)) (w : ℕ) :
    mean (rowSampler p T w) (shortfall (marginalDist p T) (rowSampler p T w)) =
      tv (marginalDist p T) (rowSampler p T w) :=
  likelihood_tv (sampler_marginalDist_nonneg hp T) (rowSampler_nonneg hp T w)
    (sampler_marginalDist_sum_one sp T) (rowSampler_sum_one hp sp T w)

theorem row_bit_projection (hp : ∀ x, 0 ≤ p x) (T : Finset (Site L)) (w : ℕ)
    {i : Site L} (hi : i ∈ T) :
    bitError p T w i =
      residualNorm (sumOut (oldOf w i \ T) (bitResidual p (retainedWindow T w i) (oldOf w i) i)) := by
  rw [bit_error_eq, deltaSite_eq_residual_norm hp T w hi, bit_projection]

/-- Extra deletions in the old history cannot increase the error when
the retained window is held fixed. -/
theorem older_losses (hp : ∀ x, 0 ≤ p x) {T T' : Finset (Site L)} {w : ℕ} {i : Site L}
    (hi : i ∈ T') (hsub : T' ⊆ T) (hwin : retainedWindow T' w i = retainedWindow T w i) :
    bitError p T' w i ≤ bitError p T w i := by
  rw [row_bit_projection hp T' w hi, row_bit_projection hp T w (hsub hi), hwin]
  exact residual_monotone (sdiff_subset_sdiff Subset.rfl hsub) _

/-- The last-row statistic, with a denominator independent of the mask.
An arbitrary enumeration also permits a rectangular subgrid in a square. -/
def lastRow {n : ℕ} (row : Fin n → Site L)
    (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w : ℕ) : ℝ :=
  (∑ j, bitError p T w (row j)) / n

theorem last_row_retained {n : ℕ} (row : Fin n → Site L)
    (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w : ℕ) :
    lastRow row p T w =
      (∑ j ∈ univ.filter (fun j => row j ∈ T), deltaSite p T w (row j)) / (2 * n) := by
  unfold lastRow
  simp only [bit_error_eq, ← sum_div, div_div]
  congr 1
  exact (sum_subset (filter_subset _ _) (fun j hj h =>
    by simp [deltaSite, show row j ∉ T from fun h' => h (mem_filter.mpr ⟨hj,h'⟩)])).symm

/-- The exact finite mixture for simulated faults and erased locations.
The reported bias is a discrepancy against the chosen exact model. -/
theorem noisy_output_bound {Ω : Type*} [Fintype Ω] {Y : Type*} [Fintype Y]
    (P : Ω → (Site L → Bool) → ℝ) (hp : ∀ a x, 0 ≤ P a x) (sp : ∀ a, ∑ x, P a x = 1)
    (T : Ω → Finset (Site L)) (w : ℕ) (K : ∀ a, (↥(T a) → Bool) → Y → ℝ)
    (hK : ∀ a, Stochastic (K a)) {u : Ω → ℝ} (hu : ∀ a, 0 ≤ u a) :
    let exactLaw := fun a => marginalDist (P a) (T a)
    let proposal := fun a => rowSampler (P a) (T a) w
    let d := tv (push u (fun a => push (exactLaw a) (K a)))
      (push u (fun a => push (proposal a) (K a)))
    let est := mean u (fun a => mean (proposal a) (shortfall (exactLaw a) (proposal a)))
    d ≤ est ∧ est ≤ mean u (fun a => ∑ i ∈ T a, bitError (P a) (T a) w i) := by
  intro exactLaw proposal d est
  have he (a) : mean (proposal a) (shortfall (exactLaw a) (proposal a)) =
      tv (exactLaw a) (proposal a) := row_likelihood (hp a) (sp a) (T a) w
  unfold est
  simp_rw [he]
  exact ⟨tv_readout hu exactLaw proposal K hK,
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (row_tv_bit_bound (hp a) (sp a) (T a) w) (hu a)⟩

end Row
end
end Paper.Empirical
