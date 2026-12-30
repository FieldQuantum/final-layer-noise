import Paper.LiteralScale
import Paper.RouteConditionalMasks
import Paper.SquareFarContrast

/-!
# Sparse erasures and small distant dependence

For each inverse power we exhibit the same logarithmic window for both
experiments. One withholds exactly k uniformly chosen outcomes, or uses
independent erasures with mean k. The common mask fraction tends to zero.
The bound is on an expectation under the true conditional probabilities.
-/

set_option autoImplicit false
namespace Paper.RouteConditional
open Finset Real Filter Topology FinalLayer Paper.Circuit
open Paper.DepthGeometry (Cyclic)
open Paper.SquareFar (logWindow logWindow_short)
open Paper.FixedCount (uniformMean)
noncomputable section

variable {d : ℕ} {A a : ℝ}

theorem fraction_vanishes (hA : 0 ≤ A) :
    Tendsto (fun L : ℕ => (logWindow A L : ℝ) / ↑(L*L)) atTop (𝓝 0) := by
  have hn : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn.inv_tendsto_atTop
    (Eventually.of_forall fun L => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1,logWindow_short hA] with L hL hw
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  change (logWindow A L : ℝ) / ↑(L*L) ≤ (L:ℝ)⁻¹
  rw [Nat.cast_mul,div_le_iff₀ (by positivity),← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  exact Nat.cast_le.mpr (by omega)

/-- The allowance D may include conditioning on the cardinality of the
mask. For large n the same logarithmic coefficient covers both terms. -/
private theorem precision {C c n w D : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hn : 4*C ≤ n)
    (hw : (a+4)/c * log n ≤ w) (hD : 0 ≤ D) (hD' : D ≤ n+1) :
    D * (2 * (C * (n * exp (-c*w) + exp (-c*w)))) ≤ n^(-a) := by
  have hC' := zero_lt_one.trans_le hC
  have hn' : 1 ≤ n := by linarith
  have hn0 := zero_lt_one.trans_le hn'
  let δ := n^(-a) / (n+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hlog := log_le_log (by positivity : 0 < 4*C) hn
  have hlog' := log_le_log (by positivity : 0 < n+1) (show n+1 ≤ n^2 by nlinarith)
  rw [log_pow] at hlog'
  push_cast at hlog'
  have hu : log (4*C*n/δ)/c ≤ w := by
    apply le_trans _ hw
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hc.le
    unfold δ
    rw [log_div (by positivity) hδ.ne',log_mul (by positivity) hn0.ne',
      log_div (by positivity) (by positivity),log_rpow hn0]
    linarith
  have hv : log (4*C/δ)/c ≤ w := by
    apply le_trans _ hu
    rw [log_div (by positivity) hδ.ne',log_div (by positivity) hδ.ne',
      log_mul (by positivity) hn0.ne']
    exact div_le_div_of_nonneg_right (by linarith [log_nonneg hn']) hc.le
  have hb := BandAudit.precision hn0 hc hC' hδ hu hv
  calc
    _ ≤ D * (2 * (δ/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num)) hD
    _ = D * δ := by ring
    _ ≤ (n+1) * δ := mul_le_mul_of_nonneg_right hD' hδ.le
    _ = _ := mul_div_cancel₀ _ (by positivity : n+1 ≠ 0)

/-- At depth at least 550 the logarithmic number of missing outcomes
is independent of the target selection rule. In particular, the two
means include the choice of a uniform target among the retained sites. -/
theorem sparse_losses (hd : 550 ≤ d) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧
      Tendsto (fun L : ℕ => (logWindow A L : ℝ) / ↑(L*L)) atTop (𝓝 0) ∧
      ∀ᶠ L : ℕ in atTop,
        let n := (↑(L*L):ℝ)
        let k := logWindow A L
        let γ := (k:ℝ)/n
        0 < k ∧ k ≤ L/4 ∧ k < L*L ∧ 0 < γ ∧ γ < 1 ∧
        ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ targets : Finset (Site L) → Finset (Site L),
          let f := circuitMean σ d k targets
          uniformMean k f ≤ n^(-a) ∧ (∑ S, maskWeight γ S * f S) ≤ n^(-a) := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  let A := (a+4)/c
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,fraction_vanishes hA.le,?_⟩
  have ht : Tendsto (fun L : ℕ => (↑(L*L):ℝ)) atTop atTop := by
    simp only [← sq]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  filter_upwards [eventually_ge_atTop 1, logWindow_short hA.le, ht.eventually (eventually_ge_atTop (4*C))]
    with L hL hw hn
  intro n k γ
  have hn' : 1 < n := by change 4*C ≤ n at hn; linarith
  have hn0 := zero_lt_one.trans hn'
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos hA (log_pos hn'))
  have hk' : k < L*L := by
    have h := Nat.le_mul_of_pos_right L hL
    change k ≤ L/4 at hw
    omega
  have hp : 0 < γ := div_pos (Nat.cast_pos.mpr hk) hn0
  have hp' : γ < 1 := (div_lt_one hn0).mpr (Nat.cast_lt.mpr hk')
  have hrate : n * γ = k := mul_div_cancel₀ _ hn0.ne'
  refine ⟨hk, hw, hk', hp, hp', ?_⟩
  intro σ hσ targets f
  have hceil : A * log n ≤ (k:ℝ) := Nat.le_ceil _
  constructor
  · exact (fixed_masks (H hσ) hL hw hk'.le targets).trans
      (precision hC hc hn hceil (zero_le_one.trans (LossCount.one_le_factor _ _))
        (min_le_left _ _))
  · have h := independent_masks (H hσ) hL hw hp.le hp'.le targets
    dsimp only at h
    rw [hrate] at h
    have he := precision hC hc hn hceil zero_le_one (show 1 ≤ n+1 by linarith)
    rw [one_mul] at he
    exact h.trans he

end
end Paper.RouteConditional
