import Paper.SpecialBounds
import BandNoiseAudit

/-! Fixed-size masks. The binomial mode estimate here uses the first moment
with a triangular weight. It is independent of the band comparison. Only the
last conditional implication uses the sharper loss scale of SM S1. -/
set_option autoImplicit false
namespace Paper.LossCount
open Finset Real MeasureTheory FinalLayer
open Paper.FixedCount Paper.SpecialUnitary Paper.Circuit Paper.FinitePrecision
open Paper.AdaptiveWindow Paper.Consequences
noncomputable section

theorem first_moment (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n+1), (j : ℝ) * countMass n p j = ↑n * p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
    have hsum : ∑ j ∈ range (n+1), countMass n p j = 1 := by
      calc
        _ = (p + (1 - p)) ^ n := (add_pow _ _ _).symm
        _ = 1 := by simp
    calc
      _ = ∑ j ∈ range (n+1), (↑n.succ * p) * countMass n p j := by
        apply sum_congr rfl
        intro j _
        have hc : (↑n.succ : ℝ) * n.choose j = (n.succ.choose j.succ : ℝ) * ↑j.succ := by
          exact_mod_cast Nat.succ_mul_choose_eq n j
        unfold countMass
        rw [Nat.succ_sub_succ_eq_sub, pow_succ]
        linear_combination -(p ^ j * p * (1 - p) ^ (n-j)) * hc
      _ = _ := by rw [← mul_sum, hsum, mul_one]

/-- The area of the discrete triangle with heights 2k+1, ..., 1. -/
private theorem triangle_sum (k : ℕ) :
    ∑ j ∈ range (2*k+1), (2*(k : ℝ)+1-j) = (k+1 : ℝ) * (2*k+1) := by
  have hs : (∑ i ∈ range (2*k+1), (i : ℝ)) * 2 = (↑(2*k+1) : ℝ) * ↑(2*k) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ i ∈ range (2*k+1), i) * 2 = (2*k+1) * (2*k) by
      rw [sum_range_id_mul_two, Nat.add_sub_cancel])
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_range]
  push_cast at hs ⊢
  linarith

/-- At np=k the exact mass at the mode is at least 1/(2k+1).
This strengthens the 1/(4k+2) bound in S6 and includes both endpoints. -/
theorem mode_lower {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : k ≤ n) (hm : ↑n * p = ↑k) :
    1 ≤ (2 * ↑k + 1) * countMass n p k := by
  let u := fun j : ℕ => 2 * (k : ℝ) + 1 - j
  let J := (range (n+1)).filter (fun j => j < 2*k+1)
  have hn (j : ℕ) : 0 ≤ countMass n p j :=
    mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)) (by positivity)
  have hu (j : ℕ) (hj : j < 2*k+1) : 0 ≤ u j := sub_nonneg.mpr (by exact_mod_cast hj.le)
  have hs : ∑ j ∈ range (n+1), countMass n p j = 1 := by
    calc
      _ = (p + (1 - p)) ^ n := (add_pow _ _ _).symm
      _ = 1 := by simp
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k+1 by positivity)
  calc
    _ = ∑ j ∈ range (n+1), u j * countMass n p j := by
      simp only [u, sub_mul, sum_sub_distrib, ← mul_sum, hs, first_moment, hm]
      ring
    _ ≤ ∑ j ∈ J, u j * countMass n p k := by
      unfold J
      rw [sum_filter]
      apply sum_le_sum
      intro j hj
      split
      · rename_i h
        exact mul_le_mul_of_nonneg_left (mode hp hp' hk hm j
          (Nat.le_of_lt_succ (mem_range.mp hj))) (hu j h)
      · rename_i h
        apply mul_nonpos_of_nonpos_of_nonneg _ (hn j)
        exact sub_nonpos.mpr (by exact_mod_cast le_of_not_gt h)
    _ ≤ ∑ j ∈ range (2*k+1), u j * countMass n p k :=
      sum_le_sum_of_subset_of_nonneg
        (fun _ hj => mem_range.mpr (mem_filter.mp hj).2)
        (fun j hj _ => mul_nonneg (hu j (mem_range.mp hj)) (hn k))
    _ = _ := by rw [← sum_mul, triangle_sum, mul_assoc]

def factor (n k : ℕ) : ℝ := min (↑n + 1) (2*↑k + 1)

theorem one_le_factor (n k : ℕ) : 1 ≤ factor n k := by
  unfold factor
  exact le_min (by simp) (by simp)

theorem condition {V : Type} [Fintype V] [DecidableEq V] {n k : ℕ}
    (hn : Fintype.card V = n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : k ≤ n) (hm : ↑n * p = ↑k) {f : Finset V → ℝ} (hf : ∀ S, 0 ≤ f S) :
    uniformMean k f ≤ factor n k * ∑ S, maskWeight p S * f S := by
  apply condition_of_mass hn hp hp' hk (zero_le_one.trans (one_le_factor n k)) _ hf
  rcases min_choice ((n : ℝ) + 1) (2*k + 1 : ℝ) with h|h
  · rw [factor, h]; exact mode_mass hp hp' hk hm
  · rw [factor, h]; exact mode_lower hp hp' hk hm

/-- Same rounded sampler, now under the SU(4) product law, with the smaller
conditioning penalty. The tail bound is for the joint draw of mask and gates. -/
theorem fixed_count :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L k : ℕ) (ε : ℝ), 2 ≤ L * L → k ≤ L * L → 0 < ε → ε ≤ 1 →
        let n := L * L
        let δ := ε / factor n k
        let z := K * log (↑n / δ)
        let f := fun S A => maskTV L d (window L z) (coinBits n δ) S (embed A)
        let μ := productHaar (CircuitIndex L d)
        z ≤ k →
        (∀ S, Integrable (f S) μ) ∧
        uniformMean k (fun S => ∫ A, f S A ∂μ) ≤ ε ∧
        ∀ t : ℝ, 0 < t → uniformMean k (fun S => μ.real {A | t ≤ f S A}) ≤ ε / t := by
  obtain ⟨d₀,h16,h⟩ := finite_retained
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨K,hK,hb⟩ := h d hd
  refine ⟨K,hK,?_⟩
  intro L k ε hn hk hε hε' n δ z f μ hz
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by unfold n; omega)
  have hD := one_le_factor n k
  have hD0 : 0 < factor n k := zero_lt_one.trans_le hD
  have hδ : 0 < δ := div_pos hε hD0
  have hδ' : δ ≤ 1 := (div_le_one hD0).mpr (hε'.trans hD)
  let p := (k : ℝ) / n
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hn0).mpr (by unfold n; exact_mod_cast hk)
  have hm : ↑n * p = (k : ℝ) := mul_div_cancel₀ _ hn0.ne'
  have hi (S) : Integrable (f S) μ := by
    simpa only [one_mul] using mask_integrable L d (window L z) (coinBits n δ) S 1
  have hnn (S) (A) : 0 ≤ f S A :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have havg : uniformMean k (fun S => ∫ A, f S A ∂μ) ≤ ε := by
    have hx := (hb L δ p hn hδ hδ' hp hp' (hz.trans hm.ge) 1).2
    simp only [one_mul] at hx
    change (∫ A, (∑ S, maskWeight p S * f S A) ∂μ) ≤ δ at hx
    rw [integral_finset_sum _ fun S _ => (hi S).const_mul _] at hx
    simp_rw [integral_const_mul] at hx
    apply (condition (n := n) (by simp [n,Site]) hp hp' hk hm
      (fun S => integral_nonneg (hnn S))).trans
    exact (mul_le_mul_of_nonneg_left hx hD0.le).trans (mul_div_cancel₀ ε hD0.ne').le
  refine ⟨hi,havg,fun t ht => (le_div_iff₀ ht).mpr ?_⟩
  apply le_trans _ havg
  unfold uniformMean
  rw [div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro S _
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (hnn S)) (hi S) t


/-- Main text, ideal marginals, with both exponents real and strictly positive.
The event includes equality at the threshold. No running-time assertion. -/
theorem high_probability :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ a b : ℝ, 0 < a → 0 < b →
      ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ L k : ℕ, 2 ≤ L * L → k ≤ L * L →
        let n : ℝ := ↑(L * L)
        let δ := n ^ (-(a+b)) / factor (L*L) k
        let w := window L (K * log (n / δ))
        let μ := productHaar (CircuitIndex L d)
        C * log n ≤ k →
        uniformMean k (fun S => μ.real {A | n ^ (-a) ≤
          maskTV L d w (coinBits (L*L) δ) S (embed A)}) ≤ n ^ (-b) := by
  obtain ⟨d₀,h16,h⟩ := fixed_count
  refine ⟨d₀,h16,fun d hd a b ha hb => ?_⟩
  obtain ⟨K,hK,hf⟩ := h d hd
  refine ⟨K*(3+a+b), K, by positivity, hK, ?_⟩
  intro L k hn hk n δ w μ hz
  have hn' : 2 ≤ n := by unfold n; exact_mod_cast hn
  have h0 : 0 < n := by linarith
  have hpow : 0 < n ^ (-(a+b)) := Real.rpow_pos_of_pos h0 _
  have hsmall : n ^ (-(a+b)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hD : 0 < factor (L*L) k := zero_lt_one.trans_le (one_le_factor _ _)
  have hdn : factor (L*L) k ≤ n ^ 2 :=
    (min_le_left _ _).trans (show n + 1 ≤ n ^ 2 by nlinarith)
  have hlog := log_le_log hD hdn
  rw [log_pow] at hlog
  push_cast at hlog
  have hrate : K * log (n / δ) ≤ k := by
    apply le_trans _ hz
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    unfold δ
    rw [log_div h0.ne' (by positivity), log_div hpow.ne' hD.ne', log_rpow h0]
    linarith
  have ht := (hf L k _ hn hk hpow hsmall hrate).2.2 (n ^ (-a)) (rpow_pos_of_pos h0 _)
  apply ht.trans
  rw [div_le_iff₀ (rpow_pos_of_pos h0 _), ← rpow_add h0, show -b + -a = -(a+b) by ring]

/-- A uniform logarithmic loss threshold absorbs the cost of conditioning.
No dependence on n is hidden in K. -/
theorem absorb_factor {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n k : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      K * log (2/ε) ≤ k → log (4*C / (ε / factor n k)) / c ≤ k := by
  let a := max 1 (4/c)
  have ha : 1 ≤ a := le_max_left _ _
  have ha0 := zero_lt_one.trans_le ha
  have hac : 4 ≤ a*c := (div_le_iff₀ hc).mp (le_max_right _ _)
  have hC0 := zero_lt_one.trans_le hC
  let b := log (4*C*a)
  have hb : 0 ≤ b := log_nonneg (by nlinarith)
  have ht : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(b / log 2 + 1) * 2 / c, by positivity, ?_⟩
  intro n k ε hε hε' hk
  have hl : log 2 ≤ log (2 / ε) :=
    log_le_log (by norm_num) ((le_div_iff₀ hε).mpr (by linarith))
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hk
  have hb' : b ≤ b / log 2 * log (2 / ε) := by
    simpa only [div_mul_cancel₀ _ ht.ne'] using
      (mul_le_mul_of_nonneg_left hl (div_nonneg hb ht.le))
  have hd : 0 < factor n k := zero_lt_one.trans_le (one_le_factor n k)
  have hdk : factor n k ≤ 2*(k:ℝ)+1 := min_le_right _ _
  have hu : factor n k / a - 1 ≤ k*c/2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ ha0]
    nlinarith [mul_le_mul_of_nonneg_left hac (Nat.cast_nonneg k)]
  have he := (log_le_sub_one_of_pos (div_pos hd ha0)).trans hu
  rw [log_div hd.ne' ha0.ne'] at he
  unfold b at hb' hk
  rw [log_mul (by positivity) ha0.ne'] at hb' hk
  rw [log_div (by norm_num) hε.ne'] at hb' hk
  rw [div_le_iff₀ hc, log_div (by positivity) (by positivity), log_div hε.ne' hd.ne']
  linarith

/-- Conditional S1-to-S6 reduction for any nonnegative mask error (already
averaged over circuits). The last premise is the missing independent-mask
estimate including the numerical allowance, not an estimate proved here. -/
theorem fixed_of_band {c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V] [DecidableEq V],
      ∀ (n k : ℕ) (ε w p : ℝ), Fintype.card V = n → 0 < n →
      k ≤ n → 0 ≤ p → p ≤ 1 → ↑n * p = ↑k → 0 < ε → ε ≤ 1 →
      K * log (2/ε) ≤ k →
      let δ := ε / factor n k
      log (4*C*n/δ) / c ≤ w →
      ∀ f : Finset V → ℝ, (∀ S, 0 ≤ f S) →
        (∑ S, maskWeight p S * f S) ≤ C * (n * exp (-c*w) + exp (-c*(n*p))) + δ/2 →
        uniformMean k f ≤ ε := by
  obtain ⟨K,hK,h⟩ := absorb_factor hc hC
  refine ⟨K,hK,?_⟩
  intro V _ _ n k ε w p hn hn0 hk hp hp' hm hε hε' hz δ hw f hf hband
  have hD : 0 < factor n k := zero_lt_one.trans_le (one_le_factor n k)
  have hδ : 0 < δ := div_pos hε hD
  have hu : log (4*C/δ)/c ≤ n*p := by rw [hm]; exact h n k ε hε hε' hz
  have ht := BandAudit.precision (Nat.cast_pos.mpr hn0) hc
    (zero_lt_one.trans_le hC) hδ hw hu
  apply (condition hn hp hp' hk hm hf).trans
  apply le_trans _ (mul_div_cancel₀ ε hD.ne').le
  exact mul_le_mul_of_nonneg_left (show (∑ S, maskWeight p S * f S) ≤ δ by linarith) hD.le

end
end Paper.LossCount
