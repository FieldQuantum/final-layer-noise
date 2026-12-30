import Paper.DepthProofLog
import Paper.DepthProofSeries

/-!
# Forward recursion with the analytic pressure before rational rounding

The account below keeps the logarithms explicit, including the first and
last layer conventions, and gives the sign of the additive correction when
the temperature is shifted.
-/
set_option autoImplicit false
namespace Paper.DepthProof
open FinalLayer Real Paper.DepthNumbers Paper.DepthCount.Walk
open Paper.DepthGeometry (Cyclic)
open Paper.ContourShape (Chart)
noncomputable section

variable {σ : ℕ → Fin 4} {W : ℕ → Labels} {L : Layers} {n i c : ℕ}

theorem Front.recurrence_log (h : Front σ W L n) (hσ : Cyclic σ) (hi : i < n)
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
  exact h.log_step hσ hi.le ht (h.log_pressure (by omega) hc hx hB hl hA hP hJ chart hw)

theorem Front.first_coefficient (h : Front σ W L n) {x : ℝ} (hx : 1 ≤ x)
    (hA : ((W 0).card:ℝ) ≤ 487872000^2*x^4) :
    log (weighted σ W L 0) ≤ (log (4/3)+(κ:ℝ))*487872000^2*x^4 ∧
    (log (4/3)+(κ:ℝ))*487872000^2*x^4 < 361/1000 * 487872000^2*x^4 := by
  have hk := kappa_pos
  have hx' := zero_lt_one.trans_le hx
  have ht : 0 ≤ log (4/3) + (κ:ℝ) :=
    add_nonneg (log_nonneg (by norm_num)) hk.le
  rw [mul_assoc _ (487872000^2),mul_assoc _ (487872000^2)]
  exact ⟨h.log_first.trans (mul_le_mul_of_nonneg_left hA ht),
    mul_lt_mul_of_pos_right Paper.DepthCount.initial_cost (by positivity)⟩

theorem log_increment {z : ℝ} (hz : 0 ≤ z) :
    z/(1+z) ≤ log (1+z) := by
  apply le_trans _ (le_log_one_add_of_nonneg hz)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [sq_nonneg z]

theorem additive_shift {x θ Q : ℝ} (hx : 1 ≤ x) (hθ : 0 < θ) (hQ : 0 ≤ Q) :
    (1-pairRatio (θ + shift x))*Q ≤ (1-pairRatio θ)*Q :=
  mul_le_mul_of_nonneg_right
    (sub_le_sub_left (pairRatio_mono hθ (le_add_of_nonneg_right (shift_nonneg hx))) _) hQ

end
end Paper.DepthProof
