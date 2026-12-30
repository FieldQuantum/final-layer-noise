import Paper.LiteralScale
import Paper.SquareFar
import Paper.DepthProofThreshold

/-!
# S8. Two samplers at the same logarithmic loss budget

The uniform and sliding-window samplers are compared to the same depolarized
output law, with the total variation distance taken before the Haar average.
The window is logarithmic for every lattice size in the limiting statement.
-/

set_option autoImplicit false
namespace Paper.SquareFar
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (productHaar embed)
open Filter Topology
noncomputable section

variable {L d w : ℕ} {K C c γ : ℝ}

def logRate (K : ℝ) (n : ℕ) : ℝ := K * log n / n

def logWindow (K : ℝ) (L : ℕ) : ℕ := ⌈K * log (↑(L*L) : ℝ)⌉₊

def windowMean (L d w : ℕ) (γ : ℝ) : ℝ :=
  ∫ U, tv (depol γ (circuitBorn L d (embed U))) (SharpModel.fair L d w γ (embed U))
    ∂productHaar (Key L d)

theorem windowMean_nonneg (L d w : ℕ) (γ : ℝ) : 0 ≤ windowMean L d w γ :=
  integral_nonneg fun _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem windowMean_le (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    windowMean L d w γ ≤ AdaptiveWindow.retainedError L d w γ := by
  have h := (SharpModel.fair_tv L d w hγ hγ').2
  simpa only [noisyBorn_depolarizing, windowMean, circuitBorn] using h

theorem logRate_zero (K : ℝ) : Tendsto (logRate K) atTop (𝓝 0) := by
  simpa only [logRate, ← mul_div_assoc, mul_zero] using log_over_n.const_mul K

theorem logRate_nonneg (hK : 0 ≤ K) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ logRate K n := by
  have h := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  exact div_nonneg (mul_nonneg hK h) (Nat.cast_nonneg _)

theorem logWindow_short (hK : 0 ≤ K) : ∀ᶠ L : ℕ in atTop, logWindow K L ≤ L/4 := by
  have ht := (logRate_zero (K*2)).eventually_le_const (by norm_num : (0:ℝ) < 1/8)
  filter_upwards [ht,eventually_ge_atTop 8] with L h hL
  have hl : (8 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := by linarith
  have hx : K*2*log L ≤ 1/8 * (L:ℝ) := (div_le_iff₀ hp).mp h
  have hz : 0 ≤ K * log (↑(L*L) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_nonneg hK (log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)))
  have hy : (logWindow K L : ℝ) < K * log (↑(L*L) : ℝ) + 1 := Nat.ceil_lt_add_one hz
  rw [Nat.cast_mul, log_mul hp.ne' hp.ne'] at hy
  refine (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ?_
  exact_mod_cast (show (logWindow K L : ℝ) * 4 ≤ L by linarith)

/-- Inverse-square tails for both exponentials at the same budget. -/
theorem log_tail (hc : 0 < c) (hK : 2/c ≤ K) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : K * log n ≤ x) : exp (-c*x) ≤ ((n:ℝ)⁻¹)^2 := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := zero_lt_one.trans_le hp
  calc
    _ ≤ exp (-(log n + log n)) := by
      rw [exp_le_exp, neg_mul, neg_le_neg_iff]
      have ha := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hK) (log_nonneg hp)
      have hb := mul_le_mul_of_nonneg_left hx hc.le
      linarith
    _ = _ := by rw [exp_neg, exp_add, exp_log hpos, mul_inv, sq]

theorem windowMean_inverse (h : SharpModel.Scale d C c) (hK : 2/c ≤ K)
    (hL : 1 ≤ L) (hw : logWindow K L ≤ L/4) (hg : logRate K (L*L) ≤ 1) :
    windowMean L d (logWindow K L) (logRate K (L*L)) ≤
      C * ((↑(L*L) : ℝ)⁻¹ + ((↑(L*L) : ℝ)⁻¹)^2) := by
  have hn : 1 ≤ L*L := Nat.mul_pos hL hL
  have hn' : (0:ℝ) < ↑(L*L) := Nat.cast_pos.mpr hn
  have hk : 0 ≤ K := (div_nonneg (by norm_num) h.pos.le).trans hK
  have h0 := logRate_nonneg hk hn
  refine (windowMean_le h0 hg).trans ((h.short _ _ _ hL hw h0 hg).trans ?_)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (zero_le_one.trans h.large)
  · have hh : K * log (↑(L*L) : ℝ) ≤ logWindow K L := Nat.le_ceil _
    refine (mul_le_mul_of_nonneg_left (log_tail h.pos hK hn hh) hn'.le).trans_eq ?_
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
  · exact log_tail h.pos hK hn (by rw [logRate, mul_div_cancel₀ _ hn'.ne'])

theorem windowMean_zero (h : SharpModel.Scale d C c) (hK : 2/c ≤ K) :
    Tendsto (fun L : ℕ => windowMean L d (logWindow K L) (logRate K (L*L))) atTop (𝓝 0) := by
  have hs : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using (tendsto_pow_atTop (by decide : 2 ≠ 0) :
      Tendsto (fun L : ℕ => L^2) atTop atTop)
  have hn : Tendsto (fun L : ℕ => (↑(L*L) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have ht : Tendsto (fun L : ℕ => C * ((↑(L*L) : ℝ)⁻¹ + ((↑(L*L) : ℝ)⁻¹)^2)) atTop
      (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] using
      (hn.inv_tendsto_atTop.add (hn.inv_tendsto_atTop.pow 2)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => windowMean_nonneg _ _ _ _) ?_
  have hk : 0 ≤ K := (div_nonneg (by norm_num) h.pos.le).trans hK
  filter_upwards [eventually_ge_atTop 1,logWindow_short hk,
    hs.eventually ((logRate_zero K).eventually_le_const zero_lt_one)] with L hL hw hγ
  exact windowMean_inverse h hK hL hw hγ

/-- For every fixed depth of at least 550 and every sufficiently large
fixed K, the same logarithmic expected loss separates the two algorithms. -/
theorem same_rate_limits_at (hd : 550 ≤ d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀,
      (∀ᶠ L : ℕ in atTop, 0 ≤ logRate K (L*L) ∧ logRate K (L*L) ≤ 1 ∧
        logWindow K L ≤ L/4) ∧
      Tendsto (fun L : ℕ => meanTV L d (logRate K (L*L))) atTop (𝓝 1) ∧
      Tendsto (fun L : ℕ => windowMean L d (logWindow K L) (logRate K (L*L))) atTop (𝓝 0) := by
  obtain ⟨C,c,_,_,H⟩ := LiteralScale.uniform_scale hd
  have h := (H CycleCircuit.standard_cyclic).to_standard
  have hp : 0 < 2/c := div_pos (by norm_num) h.pos
  refine ⟨2/c,hp,?_⟩
  intro K hK
  have hk := hp.le.trans hK
  have h0 : ∀ᶠ n : ℕ in atTop, 0 ≤ logRate K n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact logRate_nonneg hk hn
  refine ⟨?_,?_,windowMean_zero h hK⟩
  · have hs : Tendsto (fun L : ℕ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
    filter_upwards [hs.eventually h0, hs.eventually ((logRate_zero K).eventually_le_const
      zero_lt_one), logWindow_short hk] with L hL hu hw
    simpa only [sq] using And.intro hL (And.intro hu hw)
  · simpa only [sq] using far_uniform_limit d (logRate K) h0 (logRate_zero K)

theorem same_rate_limits :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀,
      (∀ᶠ L : ℕ in atTop, 0 ≤ logRate K (L*L) ∧ logRate K (L*L) ≤ 1 ∧
        logWindow K L ≤ L/4) ∧
      Tendsto (fun L : ℕ => meanTV L d (logRate K (L*L))) atTop (𝓝 1) ∧
      Tendsto (fun L : ℕ => windowMean L d (logWindow K L) (logRate K (L*L))) atTop (𝓝 0) :=
  ⟨550, by decide, fun _ hd => same_rate_limits_at hd⟩

end
end Paper.SquareFar
