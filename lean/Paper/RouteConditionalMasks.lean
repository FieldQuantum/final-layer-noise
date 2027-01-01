import Paper.RouteConditional
import Paper.ReviewTensorHistory
import Paper.CycleCircuitPrior
import Paper.GroupAssemblyDefs
import Paper.LossCount

/-!
# Averaging conditional dependence over targets, masks and circuits

The target set can be chosen from the mask. Taking all retained sites
gives a uniform retained target. Taking a fixed row includes lost sites
with zero error, as in the last-row convention in SM S10. A singleton
gives a prescribed target. Each conditional difference is averaged with
the true retained Born law before the circuit and erasure averages.
-/

set_option autoImplicit false
namespace Paper.RouteConditional
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.Empirical (bitError bit_error_eq)
open Paper.SpecialUnitary (embed productHaar)
open Paper.FixedCount (uniformMean)
noncomputable section

variable {σ : ℕ → Fin 4} {L d w k : ℕ} {C c γ : ℝ}
variable {p : (Site L → Bool) → ℝ}

/-- Set the mean to zero if the target set is empty. -/
def targetMean (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w : ℕ)
    (A : Finset (Site L)) : ℝ :=
  (∑ i ∈ A, bitError p T w i) / A.card

theorem retained_targets (hp : ∀ x, 0 ≤ p x) (T : Finset (Site L)) (w : ℕ) :
    targetMean p T w T =
      (∑ i ∈ T, tv (marginalDist p (insert i (T ∩ pastOf i)))
        (conditionalProduct p (T ∩ pastOf i) (retainedWindow T w i) i)) / T.card := by
  unfold targetMean
  exact congrArg (· / (T.card:ℝ)) (sum_congr rfl fun _ hi => bit_error_product hp hi w)

theorem single_target (p : (Site L → Bool) → ℝ) (T : Finset (Site L)) (w : ℕ)
    (i : Site L) : targetMean p T w {i} = bitError p T w i := by
  simp [targetMean]

theorem target_bounds (hp : ∀ x, 0 ≤ p x) (T : Finset (Site L)) (w : ℕ)
    (A : Finset (Site L)) :
    0 ≤ targetMean p T w A ∧
      targetMean p T w A ≤ 2 * tv (marginalDist p T) (rowSampler p T w) := by
  have hn (i : Site L) : 0 ≤ bitError p T w i := by
    rw [bit_error_eq,deltaSite]
    apply div_nonneg _ (by norm_num)
    split
    · exact sum_nonneg fun x _ => mul_nonneg (hp x) (abs_nonneg _)
    · exact le_rfl
  refine ⟨div_nonneg (sum_nonneg fun i _ => hn i) (by positivity),?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp only [targetMean,sum_empty,zero_div]
    unfold tv
    positivity
  apply (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ha) : (0:ℝ) < A.card)).mpr
  calc
    _ ≤ ∑ _i ∈ A, 2 * tv (marginalDist p T) (rowSampler p T w) := by
      refine sum_le_sum fun i _ => ?_
      rw [bit_error_eq]
      linarith [ReviewS8square.deltaSite_le_tv hp T w i]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

/-- Average over a fresh product of independent SU(4) gates at a fixed
mask S. The target selection rule receives only the mask. -/
def circuitMean (σ : ℕ → Fin 4) (d w : ℕ) (A : Finset (Site L) → Finset (Site L))
    (S : Finset (Site L)) : ℝ :=
  ∫ U, targetMean (born σ L d (embed U)) (univ \ S) w (A S) ∂productHaar (Index σ L d)

theorem circuit_bounds (σ : ℕ → Fin 4) (d w : ℕ) (A : Finset (Site L) → Finset (Site L))
    (S : Finset (Site L)) :
    let μ := productHaar (Index σ L d)
    let f := fun U => targetMean (born σ L d (embed U)) (univ \ S) w (A S)
    Integrable f μ ∧ 0 ≤ circuitMean σ d w A S ∧
      circuitMean σ d w A S ≤ 2 * maskError σ L d w S := by
  intro μ f
  let T := univ \ S
  let g := fun q => targetMean q T w (A S)
  let ν := HaarMeasure.circuitHaar (Index σ L d)
  have hi : Integrable (fun U => g (born σ L d U)) ν := by
    refine (integrable_finset_sum (A S) (f := fun i U => bitError (born σ L d U) T w i)
      fun i _ => ?_).div_const _
    by_cases h : i ∈ T
    · obtain ⟨he,hd⟩ := ReviewTensor.history_partition T w i
      simpa only [bit_error_eq,deltaSite,if_pos h,he] using
        (integrable_spin (σ := σ) (d := d) hd i).div_const 2
    · simp only [bit_error_eq,deltaSite,if_neg h,zero_div]
      exact integrable_const _
  have ht := born_transfer g hi 1
  simp only [one_mul] at ht
  refine ⟨ht.1,integral_nonneg (fun U => (target_bounds
    (born_nonneg σ L d (embed U)) T w (A S)).1),?_⟩
  change (∫ U, g (born σ L d (embed U)) ∂productHaar (Index σ L d)) ≤ _
  rw [ht.2]
  have hb := (integrable_tv_retained (σ := σ) (d := d) T w).const_mul 2
  refine (integral_mono hi hb (fun U =>
    (target_bounds (born_nonneg σ L d U) T w (A S)).2)).trans_eq ?_
  rw [integral_const_mul]
  rfl

/-- The Bernoulli estimate holds for every mask-dependent target set,
including precisely the retained set. -/
theorem independent_masks (h : GroupAssembly.Scale σ d C c)
    (hL : 1 ≤ L) (hw : w ≤ L/4) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (A : Finset (Site L) → Finset (Site L)) :
    let n := (↑(L*L):ℝ)
    (∑ S, maskWeight γ S * circuitMean σ d w A S) ≤
      2 * (C * (n * exp (-c*w) + exp (-c*(n*γ)))) := by
  intro n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.short L w γ hL hw h₀ h₁) (by norm_num))
  rw [retainedError,mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (circuit_bounds σ d w A S).2.2
    (mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _))

/-- Uniform masks of size k are obtained by conditioning independent
losses of rate k/n. Only the mask law is conditioned. -/
theorem fixed_masks (h : GroupAssembly.Scale σ d C c)
    (hL : 1 ≤ L) (hw : w ≤ L/4) (hk : k ≤ L*L)
    (A : Finset (Site L) → Finset (Site L)) :
    let n := (↑(L*L):ℝ)
    uniformMean k (circuitMean σ d w A) ≤
      LossCount.factor (L*L) k * (2 * (C * (n * exp (-c*w) + exp (-c*k)))) := by
  intro n
  have hn : 0 < n := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  let r := (k:ℝ)/n
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hn.le
  have hr' : r ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr hk)
  have hm : ↑(L*L) * r = (k:ℝ) := mul_div_cancel₀ _ hn.ne'
  have hc : Fintype.card (Site L) = L*L := by simp [Site]
  have hb := independent_masks h hL hw hr hr' A
  dsimp only at hb
  rw [hm] at hb
  exact (LossCount.condition hc hr hr' hk hm
    (fun S => (circuit_bounds σ d w A S).2.1)).trans
      (mul_le_mul_of_nonneg_left hb (zero_le_one.trans (LossCount.one_le_factor _ _)))

end
end Paper.RouteConditional
