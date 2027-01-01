import Paper.RouteCostModelSampling

/-!
# The literal arXiv cutoff

In the arXiv Methods the same multiplier K appears in both log(2n/ε)
and log(2/ε). Applying the loss inequality at ε/n (as well as at ε)
connects both ceilings to the physical estimate with prefactor C.
The upper window is integer-computable. Neither cutoff comparison
assumes that the error of a rounded sampler is monotone in the width.
-/
set_option autoImplicit false
namespace Paper.NewMethods
open Real
open Paper.OracleInput (scale scale_pos rows rows_eq log_le_scale)
open Paper.AdaptiveWindow (window)
noncomputable section

variable {C c K ε γ : ℝ} {n L M : ℕ}

def printed (L : ℕ) (K ε : ℝ) := window L (K * log (2 * ↑(L*L) / ε))

def Multiplier (C c K : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ 1 → log (4*C/x)/c ≤ K * log (2/x)

/-- The coefficient is chosen before the tolerance and lattice size.
Its lower bound makes n=1 infeasible for the loss condition. -/
theorem multiplier (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ 2 ≤ K * log 2 ∧ Multiplier C c K := by
  obtain ⟨Z,hZ,h⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  have ht : 0 < log 2 := log_pos (by norm_num)
  refine ⟨max Z (2 / log 2), lt_max_of_lt_left hZ,
    (div_le_iff₀ ht).mp (le_max_right _ _), ?_⟩
  intro x hx hx'
  rw [show 4*C = 2*(2*C) by ring]
  have hlog := log_nonneg ((one_le_div hx).mpr (show x ≤ 2 by linarith))
  exact (h x hx hx').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)

theorem width_scale (hK : Multiplier C c K) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    log (4*C*n/ε)/c ≤ K * log (2*n/ε) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := hK (ε/n) (by positivity) ((div_le_one (by positivity)).mpr (he'.trans h1))
  rwa [div_div_eq_mul_div, div_div_eq_mul_div] at h

theorem window_mono (L : ℕ) {x y : ℝ} (h : x ≤ y) : window L x ≤ window L y := by
  have hh := Nat.ceil_mono h
  unfold window
  split_ifs <;> omega

theorem sandwich (hK : 0 < K) (hk : Multiplier C c K) (hL : 1 ≤ L) (he : 0 < ε)
    (he' : ε ≤ 1) (hm : 1 ≤ ε*M) :
    ArticleWindow.cutoff L C c ε ≤ printed L K ε ∧
    printed L K ε ≤ rows L ⌈2*K⌉₊ M ∧ (printed L K ε ≤ L/4 ∨ printed L K ε = L) := by
  have hn := Nat.mul_pos hL hL
  refine ⟨window_mono L (width_scale hk hn he he'), ?_, ?_⟩
  · rw [rows_eq]
    apply window_mono
    have hle : log 2 ≤ (scale (L*L) M : ℝ) := by
      have : (1 : ℝ) ≤ scale (L*L) M := by exact_mod_cast scale_pos (L*L) M
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [mul_div_assoc, log_mul (by norm_num) (by positivity), Nat.cast_mul ⌈2*K⌉₊]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (2*K)) (Nat.cast_nonneg _))
    rw [show 2*K*(scale (L*L) M : ℝ) = K*(scale (L*L) M + (scale (L*L) M : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add hle (log_le_scale hn he hm)) hK.le
  · unfold printed window
    split
    · exact Or.inl ‹_›
    · exact Or.inr rfl

/-- The feasibility condition bounds the requested input precision by a
linear function of n even when the requested error is very small. -/
theorem log_budget (hK : 0 < K) (hL : 1 ≤ L) (he : 0 < ε) (hγ : γ ≤ 1)
    (hr : K * log (2/ε) ≤ ↑(L*L)*γ) :
    log (2*↑(L*L)/ε) ≤ log ↑(L*L) + ↑(L*L)/K := by
  have hn := Nat.mul_pos hL hL
  rw [show 2*↑(L*L)/ε = (↑(L*L):ℝ)*(2/ε) by ring, log_mul (by positivity) (by positivity)]
  rw [mul_comm K] at hr
  exact add_le_add le_rfl ((le_div_iff₀ hK).mpr
    (hr.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hγ)))

theorem enough_sites (hK : 0 < K) (h2 : 2 ≤ K * log 2) (he : 0 < ε) (he' : ε ≤ 1)
    (hγ : γ ≤ 1) (hr : K * log (2/ε) ≤ ↑n*γ) : 2 ≤ n := by
  have hl : log 2 ≤ log (2/ε) :=
    log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have : (2:ℝ) ≤ n := h2.trans ((mul_le_mul_of_nonneg_left hl hK.le).trans
    (hr.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hγ)))
  exact_mod_cast this

theorem width_log (hK : 0 < K) (hn : 2 ≤ L*L) (he : 0 < ε) (he' : ε ≤ 1) :
    printed L K ε < 4 * ⌈K * log (2*↑(L*L)/ε)⌉₊ ∧
    (printed L K ε : ℝ) ≤ 4 * (2*K + 1/log 2) * log (↑(L*L)/ε) := by
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hn' : (2:ℝ) ≤ ↑(L*L) := by exact_mod_cast hn
  have hl : log 2 ≤ log (↑(L*L)/ε) :=
    log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))
  have hsplit : log (2*↑(L*L)/ε) = log 2 + log (↑(L*L)/ε) := by
    rw [mul_div_assoc,log_mul (by norm_num) (by positivity)]
  have hz : 0 < K * log (2*↑(L*L)/ε) := by
    rw [hsplit]
    exact mul_pos hK (add_pos ht (ht.trans_le hl))
  constructor
  · have := Nat.ceil_pos.mpr hz
    unfold printed window
    split <;> omega
  · refine (AdaptiveWindow.window_le L hz.le).trans ?_
    rw [hsplit, mul_assoc 4, add_mul, one_div, ← div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ((one_le_div ht).mpr hl)) (by norm_num)
    rw [mul_assoc, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le

end
end Paper.NewMethods
