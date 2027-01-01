import Paper.DepthProofLog
import Mathlib.Analysis.MeanInequalities

/-!
# The Hölder step in the forward update (SM 3181–3190)

Split each coefficient between the two weighted moments before applying
finite Hölder. The product bound holds even for vanishing coefficients.
The logarithmic recurrence then uses positivity of the generated moments
and the analytic contour pressure before rounding.
-/

set_option autoImplicit false

namespace Paper.DepthProof
open FinalLayer Finset Real Paper.SwapScheduleConcrete
open Paper.DepthNumbers Paper.DepthCount Paper.DepthCount.Walk
open Paper.DepthGeometry (Cyclic disagreements)
open Paper.ContourShape (Chart)
open scoped Classical
noncomputable section

/-- Both Hölder weights are strictly positive in each of the three potential rows. -/
theorem eta_lt_one (t : Step) {θ : ℝ} (hθ : 0 < θ) : eta t θ < 1 := by
  have := Paper.DepthProof.kappa_pos
  apply (div_lt_one (by positivity)).mpr
  cases t <;> norm_num [Step.b] <;> linarith

/-- The two factors keep the same coefficients. No unit cap, normalization
or positivity of their sum is required. -/
theorem holder_mix {ι : Type*} {s : Finset ι} {a : ι → ℝ} (f g : ι → ℝ)
    (t : Step) {θ : ℝ} (hθ : 0 < θ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i * exp (mix t θ (f i) (g i)) ≤
      (∑ i ∈ s, a i * exp (f i)) ^ (1 - eta t θ) *
      (∑ i ∈ s, a i * exp (g i)) ^ eta t θ := by
  have hη := eta_pos t hθ
  have hη' := eta_lt_one t hθ
  have h₁ := sub_pos.mpr hη'
  have hp (u : ι → ℝ) (i : ι) (hi : i ∈ s) : 0 ≤ a i * exp (u i) :=
    mul_nonneg (ha i hi) (exp_pos _).le
  have cancel (u : ι → ℝ) {b : ℝ} (hb : 0 < b) :
      ∑ i ∈ s, ((a i * exp (u i)) ^ b) ^ b⁻¹ = ∑ i ∈ s, a i * exp (u i) :=
    sum_congr rfl fun i hi => rpow_rpow_inv (hp u i hi) hb.ne'
  have h := inner_le_Lp_mul_Lq_of_nonneg s
    (HolderConjugate.one_sub_inv_inv hη hη')
    (fun i hi => rpow_nonneg (hp f i hi) (1 - eta t θ))
    (fun i hi => rpow_nonneg (hp g i hi) (eta t θ))
  rw [cancel f h₁, cancel g hη, one_div, one_div, inv_inv, inv_inv] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) h
  rw [mul_rpow (ha i hi) (exp_pos _).le, mul_rpow (ha i hi) (exp_pos _).le,
    mul_mul_mul_comm, ← rpow_add_of_nonneg (ha i hi) h₁.le hη.le, sub_add_cancel,
    rpow_one, ← exp_mul, ← exp_mul, ← exp_add, mul_comm (f i), mul_comm (g i), mix]

variable {σ : ℕ → Fin 4} {W : ℕ → Labels} {L : Layers} {n i c : ℕ}

/-- Apply the averaged growing-layer tilt on the aligned support, then
separate the potential and the contour penalty with Hölder. -/
theorem Front.holder_step (h : Front σ W L n) (hσ : Cyclic σ) (hi : i ≤ n)
    {θ : ℝ} (hθ : 0 < θ) :
    let η := eta (kind σ i) θ
    weighted σ W L (i+1) ≤ weighted σ W L i ^ (1-η) *
      (forwardLaw W L i (fun S => exp (-θ * disagreements (W i) S))) ^ η *
      exp (364/1000 * (W (i+1) \ W i).card) := by
  obtain ⟨a,ha,hf,hal,_⟩ := h.coefficients (by omega : i ≤ n+1)
  have hh := holder_mix (fun S => (κ:ℝ) * potential σ i (W i) S)
    (fun S => -θ * disagreements (W i) S) (kind σ i) hθ ha
  dsimp only [weighted]
  rw [h.law_step hi, hf, hf, hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun S hS => ?_
  by_cases hp : 0 < a S
  · have halign := hal S hS hp
    have ht := growing_tilt hσ (h.layer (i+1) (by omega))
      (h.mono i (i+1) (by omega) (by omega)) (mem_powerset.mp hS) halign
    rw [mul_assoc, ← exp_add]
    exact mul_le_mul_of_nonneg_left (ht.trans (exp_le_exp.mpr (add_le_add
      (exponent_interpolation _ hθ (potential_aligned hσ halign)) le_rfl))) hp.le
  rw [le_antisymm (le_of_not_gt hp) (ha S hS), zero_mul, zero_mul, zero_mul]

/-- Equation (SM depth-recursion), obtained from the two moment factors
and the unrounded pressure on the old slice. -/
theorem Front.holder_recurrence_log (h : Front σ W L n) (hσ : Cyclic σ) (hi : i < n)
    {x B ℓ : ℝ} {A P J : ℕ} (hc : Scheduled c) (hx : 1 ≤ x) (hB : 0 ≤ B)
    (hl : 1320 ≤ ℓ) (hA : (A:ℝ) ≤ 487872000^2*x^4)
    (hP : (P:ℝ) ≤ 4*487872000*x^2 + B*ℓ) (hJ : (J:ℝ) ≤ 4+4*B)
    (chart : Chart (W i) A P J) (hw : island side (W i)) :
    let η := eta (kind σ i) (theta c + shift x)
    log (weighted σ W L (i+1)) ≤ (1-η)*log (weighted σ W L i) +
      η*(pressureCost c + 35/100*B*ℓ) + 364/1000 * (W (i+1) \ W i).card := by
  have hc' : (0:ℝ) < c := by exact_mod_cast (show 0 < c by have := code_ge hc; omega)
  have ht : 0 < theta c + shift x :=
    add_pos_of_pos_of_nonneg (by unfold theta; positivity) (shift_nonneg hx)
  have hp := h.log_pressure (by omega : i ≤ n+1) hc hx hB hl hA hP hJ chart hw
  have hpot := weighted_pos σ W L i
  have hpen := forward_positive (fun S => exp (-(theta c + shift x) * disagreements (W i) S))
    (fun _ => exp_pos _) W L i
  have hh := log_le_log (weighted_pos _ _ _ _) (h.holder_step hσ hi.le ht)
  rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by positivity) (by positivity),
    log_rpow hpot, log_rpow hpen, log_exp] at hh
  exact hh.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hp (eta_pos _ ht).le)) le_rfl)

end
end Paper.DepthProof
