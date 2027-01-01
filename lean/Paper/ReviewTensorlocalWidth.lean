import Paper.ArticleWindow
import Paper.OracleInputFineCost

/-!
# Methods, the printed cutoff and precision budget

The real logarithmic ceiling enters only as a mathematical cutoff. The
integer routine in ArticleWindow also works from this cutoff through its
computable upper majorant. The elementary estimates below keep the
separate quarter budgets and the literal width of Methods.
-/
set_option autoImplicit false
namespace Paper.Methods
open Real Paper.ArticleWindow Paper.OracleInput Paper.CyclePrecision
noncomputable section

variable {n L w : ℕ} {γ ε C c : ℝ}

theorem quarter_terms (hn : 0 < n) (hC : 1 ≤ C) (hc : 0 < c) (he : 0 < ε)
    (hr : log (4*C/ε)/c ≤ (n:ℝ)*γ) :
    let W := ⌈log (4*C*(n:ℝ)/ε)/c⌉₊
    C * ((n:ℝ) * exp (-c*W)) ≤ ε/4 ∧ C * exp (-c*((n:ℝ)*γ)) ≤ ε/4 := by
  have hCp := zero_lt_one.trans_le hC
  have budget (v x : ℝ) (hv : 0 < v) (h : log (4*v/ε)/c ≤ x) :
      v * exp (-c*x) ≤ ε/4 := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have hh := (div_le_iff₀ hc).mp h
    rw [mul_comm x c] at hh
    have hu := (log_le_iff_le_exp (show 0 < 4*v/ε by positivity)).mp hh
    linarith [(div_le_iff₀ he).mp hu]
  intro W
  rw [← mul_assoc C]
  exact ⟨budget (C*n) W (by positivity) (by rw [← mul_assoc]; exact Nat.le_ceil _),
    budget C _ hCp hr⟩

theorem sufficient_of_sharp (hC : 1 ≤ C) (hc : 0 < c) (he : 0 < ε)
    (hr : log (4*C/ε)/c ≤ (n:ℝ)*γ) : Sufficient (1/c) n γ ε := by
  left
  have h := log_le_log (by positivity : (0:ℝ) < 2/ε)
    (div_le_div_of_nonneg_right (by linarith : 2 ≤ 4*C) he.le)
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right h hc.le).trans hr

theorem log_inverse (hC : 1 ≤ C) (hc : 0 < c) (he : 0 < ε) (hg : γ ≤ 1)
    (hr : log (4*C/ε)/c ≤ (n:ℝ)*γ) : log (1/ε) ≤ c * n := by
  have hu := (div_le_iff₀ hc).mp (hr.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hg))
  rw [mul_comm]
  exact (log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) he.le)).trans hu

theorem cutoff_width (hL : 1 ≤ L) (hC : 1 ≤ C) (hc : 0 < c)
    (he : 0 < ε) (he' : ε ≤ 1) :
    let z := log (4*C*↑(L*L)/ε)/c
    let W := ⌈z⌉₊
    let w := cutoff L C c ε
    w < 4*W ∧ w ≤ L ∧ (w:ℝ) ≤ 4 * (z+1) := by
  intro z W w
  have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast (Nat.mul_pos hL hL)
  have hz : 0 < z := by
    apply div_pos _ hc
    apply log_pos
    rw [lt_div_iff₀ he]
    nlinarith
  have hW : 0 < W := Nat.ceil_pos.mpr hz
  refine ⟨?_, ?_, AdaptiveWindow.window_le _ hz.le⟩
  · change (if W ≤ L/4 then W else L) < _
    split <;> omega
  · change (if W ≤ L/4 then W else L) ≤ _
    split <;> omega

def widthConstant (C c : ℝ) := 4 * ((log (4*C)/log 2 + 1)/c + 1/log 2)

theorem cutoff_log (hn : 2 ≤ L*L) (hC : 1 ≤ C) (hc : 0 < c)
    (he : 0 < ε) (he' : ε ≤ 1) :
    (cutoff L C c ε : ℝ) ≤ widthConstant C c * log (↑(L*L)/ε) := by
  have hL : 1 ≤ L := by
    by_contra! h
    have : L = 0 := by omega
    simp [this] at hn
  have hn' : (2:ℝ) ≤ ↑(L*L) := by exact_mod_cast hn
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hle : log 2 ≤ log (↑(L*L)/ε) := log_le_log (by norm_num)
    ((le_div_iff₀ he).mpr (by linarith))
  have h4 : 0 ≤ log (4*C) := log_nonneg (by linarith)
  have hu : 1 ≤ log (↑(L*L)/ε)/log 2 := (one_le_div h2).mpr hle
  have hv := mul_le_mul_of_nonneg_left hu h4
  refine (cutoff_width hL hC hc he he').2.2.trans ?_
  rw [mul_div_assoc, log_mul (by linarith : 4*C ≠ 0) (by positivity)]
  unfold widthConstant
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (add_le_add (show log (4*C) ≤ log (4*C) *
      (log (↑(L*L)/ε)/log 2) by simpa using hv) le_rfl) hc.le) hu)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  ring

end
end Paper.Methods
