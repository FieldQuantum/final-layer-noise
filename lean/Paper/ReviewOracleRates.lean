import Paper.SharpModel
import Paper.SquareFarEmpty

/-!
# Loss parameters in S1 and S6

The exact threshold, including its accuracy dependence, and the original
constant obtained from the supremum in the fixed-count argument.
-/
set_option autoImplicit false
namespace Paper.ReviewOracle
open Real Filter Topology
noncomputable section
variable {c C ε : ℝ}

def lossCurve (c x : ℝ) := (4*x+2)*exp (-c*x/2)

theorem curve_bound (hc : 0 < c) :
    BddAbove (lossCurve c '' Set.Ici 0) := by
  let b := max 2 (8/c)
  have hb : 2 ≤ b := le_max_left _ _
  have ht : 8 ≤ b*c := (div_le_iff₀ hc).mp (le_max_right _ _)
  refine ⟨b,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change 0 ≤ x at hx
  rw [lossCurve,neg_mul,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (c*x/2)) (by linarith : 0 ≤ b))
  linarith [mul_le_mul_of_nonneg_right ht hx]

def lossCoefficient (C c : ℝ) := 4*C*sSup (lossCurve c '' Set.Ici 0)

theorem scale_condition (hc : 0 < c) (hC : 1 ≤ C) :
    let A := lossCoefficient C c
    8 ≤ A ∧ ∃ K : ℝ, 0 < K ∧ ∀ (x ε : ℝ), 0 ≤ x → 0 < ε → ε ≤ 1 →
      2/c * log (A/ε) ≤ K*log (2/ε) ∧
      (2/c * log (A/ε) ≤ x → 4*C*(4*x+2)*exp (-c*x) ≤ ε) := by
  intro A
  have hA : 8 ≤ A := by
    have h := le_csSup (curve_bound hc)
      (Set.mem_image_of_mem (lossCurve c) (Set.left_mem_Ici (a := 0)))
    rw [show lossCurve c 0 = 2 by norm_num [lossCurve]] at h
    unfold A lossCoefficient
    nlinarith
  obtain ⟨K,hK,h⟩ := SharpModel.log_constant (A := A/2) (by linarith) (half_pos hc)
  refine ⟨hA,K,hK,?_⟩
  intro x ε hx he he'
  constructor
  · have hh := h ε he he'
    rw [show 2*(A/2)=A by ring,show log (A/ε)/(c/2) = 2/c*log (A/ε) by ring] at hh
    exact hh
  intro hl
  have hu : 4*C*lossCurve c x ≤ A := mul_le_mul_of_nonneg_left
    (le_csSup (curve_bound hc) (Set.mem_image_of_mem _ hx)) (by linarith)
  have ht : A/ε ≤ exp (c*x/2) := by
    apply (log_le_iff_le_exp (div_pos (by linarith : 0 < A) he)).mp
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hl
    linarith
  have hd := (div_le_iff₀ he).mp ht
  apply le_of_mul_le_mul_right _ (exp_pos (c*x/2))
  rw [mul_assoc _ (exp _) _,← exp_add,show -c*x+c*x/2 = -c*x/2 by ring,
    mul_comm ε,mul_assoc (4*C)]
  exact hu.trans hd

theorem accuracy_divergence (hc : 0 < c) (hC : 1 ≤ C) :
    Tendsto (fun ε : ℝ => log (4*C/ε)/c) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun ε : ℝ => 4*C/ε) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by linarith)
  exact (tendsto_log_atTop.comp h).atTop_div_const hc

theorem inverse_power_threshold (hc : 0 < c) (hC : 1 ≤ C) {a : ℝ} (ha : 0 < a) :
    let count := fun n : ℕ => log (4*C / (n:ℝ)^(-a))/c
    0 < a/c ∧ (∀ n : ℕ, 1 ≤ n → count n = (log (4*C) + a * log n)/c) ∧
    Tendsto (fun n => count n / log n) atTop (𝓝 (a/c)) ∧
    Tendsto (fun n => count n / n) atTop (𝓝 0) := by
  intro count
  have he (n : ℕ) (hn : 1 ≤ n) :
      count n = (log (4*C) + a * log n)/c := by
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    unfold count
    rw [log_div (by linarith) (by positivity),log_rpow hn',neg_mul,sub_neg_eq_add]
  refine ⟨div_pos ha hc,he,?_,?_⟩
  · have ht := (tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
    have h := (((ht.const_mul (log (4*C))).add_const a).div_const c)
    rw [mul_zero,zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < n)
    simp only [Function.comp_apply,he n hn.le]
    field_simp
    exact Or.inl (mul_comm _ _)
  · have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    have h := (((ht.const_mul (log (4*C))).add
      (SquareFar.log_over_n.const_mul a)).div_const c)
    rw [mul_zero,mul_zero,add_zero,zero_div] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [Pi.inv_apply,he n hn]
    ring

end
end Paper.ReviewOracle
