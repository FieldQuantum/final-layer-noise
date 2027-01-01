import Paper.Seeded.PrecisionBounds
import Paper.Seeded.FixedCount

/-! Parameter feasibility, fixed-cardinality losses and a tail estimate for the
rounded sampler. The mask and the circuit are independent throughout. -/
set_option autoImplicit false
namespace Paper.Seeded.Consequences
open Finset Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.HaarMeasure Paper.Seeded.ChannelsConcrete Paper.Seeded.FinitePrecision
open Paper.Seeded.AdaptiveWindow Paper.Seeded.FixedCount Paper.Seeded.IntegerQuery
noncomputable section

/-- For every positive fixed rate and tolerance, the rate hypothesis is eventually
satisfied even on the short-window branch. No asymptotic hypothesis on K is needed. -/
theorem feasible_windows {K γ ε : ℝ} (hK : 0 < K) (hγ : 0 < γ)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let z := K * log (↑(L * L) / ε)
      2 ≤ L ∧ 1 ≤ ⌈z⌉₊ ∧ ⌈z⌉₊ ≤ L / 4 ∧ z ≤ ↑(L * L) * γ := by
  let A := 16 * K
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨L₀, h₀⟩ := exists_nat_gt
    (max 2 (max (1 / γ) (8 * (K * (2 * log A - log ε) + 1))))
  refine ⟨L₀, ?_⟩
  intro L hL z
  have hlarge := h₀.le.trans (Nat.cast_le.mpr hL)
  rcases max_le_iff.mp hlarge with ⟨h2, h⟩
  rcases max_le_iff.mp h with ⟨hg, hs⟩
  have hpos : 0 < (L : ℝ) := by linarith
  have hz : z = K * (2 * log L - log ε) := by
    unfold z
    rw [Nat.cast_mul, log_div (by positivity) hε.ne', log_mul hpos.ne' hpos.ne', two_mul]
  have hlog := log_le_sub_one_of_pos (div_pos hpos hA)
  rw [log_div hpos.ne' hA.ne'] at hlog
  have hcancel : 16 * K * ((L : ℝ) / A) = L := mul_div_cancel₀ _ hA.ne'
  have hsmall : 4 * (z + 1) ≤ L := by
    rw [hz]
    linarith [mul_le_mul_of_nonneg_left hlog hK.le]
  have hzpos : 0 < z := by
    apply mul_pos hK
    apply log_pos
    rw [lt_div_iff₀ hε, Nat.cast_mul]
    nlinarith
  have hc : (⌈z⌉₊ : ℝ) * 4 ≤ L := by linarith [Nat.ceil_lt_add_one hzpos.le]
  refine ⟨by exact_mod_cast h2, Nat.ceil_pos.mpr hzpos,
    (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by exact_mod_cast hc), ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact (show z ≤ (L : ℝ) by linarith).trans
    (le_mul_of_one_le_right hpos.le ((div_le_iff₀ hγ).mp hg))

/-- The fixed-count hypothesis eventually admits a proper nonempty loss set.
In fact the rounded-up sufficient threshold is at most one quarter of a row. -/
theorem feasible_fixed_count {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let n : ℝ := ↑(L * L)
      let z := K * log (n * (n + 1) / ε)
      1 ≤ ⌈z⌉₊ ∧ ⌈z⌉₊ ≤ L / 4 ∧ ⌈z⌉₊ < L * L := by
  obtain ⟨L₀, h⟩ := feasible_windows (show 0 < 2*K by positivity)
    (show (0 : ℝ) < 1 by norm_num) (show 0 < ε / 2 by positivity) (by linarith)
  refine ⟨L₀, ?_⟩
  intro L hL n z
  obtain ⟨h2, _, hsmall, _⟩ := h L hL
  have hn : 2 ≤ n := by unfold n; exact_mod_cast (show 2 ≤ L * L by nlinarith)
  have hp : 0 < n := by linarith
  have hpos : 1 < n * (n+1) / ε := (lt_div_iff₀ hε).mpr (by nlinarith)
  have hu : n * (n+1) / ε ≤ (n / (ε / 2)) ^ 2 := by
    rw [div_div_eq_mul_div, div_pow, div_le_div_iff₀ hε (by positivity), pow_two ε,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hε.le
    nlinarith [mul_le_mul_of_nonneg_left hε' (show 0 ≤ n*(n+1) by positivity)]
  have hz : z ≤ 2 * K * log (n / (ε / 2)) := by
    have he := mul_le_mul_of_nonneg_left (log_le_log (by linarith) hu) hK.le
    rw [log_pow] at he
    push_cast at he
    unfold z
    linarith
  have hc := (Nat.ceil_mono hz).trans hsmall
  exact ⟨Nat.ceil_pos.mpr (mul_pos hK (log_pos hpos)), hc, hc.trans_lt
    ((show L / 4 < L by omega).trans_le (Nat.le_mul_of_pos_right L (by omega)))⟩

/-- A fixed nonunital channel needs no additional rate hypothesis at sufficiently
large L. The bounded error is for its actual noisy output distribution. -/
theorem eventual_nonunital :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (N : QubitChannel), applyChannel N 1 ≠ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ L₀ : ℕ, ∀ L ≥ L₀,
          let w := ⌈K * log (↑(L * L) / ε)⌉₊
          let b := coinBits (L * L) ε
          1 ≤ w ∧ w ≤ L / 4 ∧
            (∫ U, tv (noisyBorn N (circuitState L d U)) (dyadicChannel N w b U)
              ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε := by
  obtain ⟨d₀, h16, h⟩ := concrete_dyadic_retained
  refine ⟨d₀, h16, fun d hd => ?_⟩
  obtain ⟨K, hK, hr⟩ := h d hd
  refine ⟨K, hK, fun N hN ε hε hε' => ?_⟩
  obtain ⟨L₀, hL⟩ := feasible_windows hK (nonunital_gammaEff_pos N hN) hε hε'
  refine ⟨L₀, ?_⟩
  intro L hge w b
  obtain ⟨h2, hlo, hhi, hg⟩ := hL L hge
  refine ⟨hlo, hhi, ?_⟩
  have hb := (dyadic_channel (by omega : 2 ≤ d) hr N h2 hε hε' hg).2
  simpa only [window, if_pos hhi] using hb

def maskTV (L d w b : ℕ) (S : Finset (Site L)) (U : Gates L d) : ℝ :=
  tv (marginalDist (circuitBorn L d U) (univ \ S))
    (seedLaw U w (L * L + b) b (univ \ S))

theorem maskTV_integrable (L d w b : ℕ) (S : Finset (Site L)) :
    Integrable (maskTV L d w b S) (circuitHaar (Fin (circuitEdges L d).length)) := by
  have he : maskTV L d w b S = fun U : Gates L d =>
      tv (marginalDist (circuitBorn L d U) (univ \ S))
        ((GatePrecision.rule U (L * L + b) b).law (univ \ S) w) := by
    funext U
    rw [maskTV, seedLaw_eq]
  rw [he]
  exact integrable_gate_tv (univ \ S) w (L * L + b) b

/-- Uniform k-subsets and the product Haar law. The precision is chosen for ε/(n+1)
before conditioning. Markov's inequality is on the joint (mask, circuit) experiment. -/
theorem fixed_count_dyadic {d : ℕ} {K : ℝ} (h : RoundedGuarantee d K)
    {L k : ℕ} (hn : 2 ≤ L * L) (hk : k ≤ L * L) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    let n := L * L
    let δ := ε / (↑n + 1)
    let z := K * log (↑n * (↑n + 1) / ε)
    let f := maskTV L d (window L z) (coinBits n δ)
    let μ := circuitHaar (Fin (circuitEdges L d).length)
    z ≤ k →
    uniformMean k (fun S => ∫ U, f S U ∂μ) ≤ ε ∧
      ∀ t : ℝ, 0 < t → uniformMean k (fun S => μ.real {U | t ≤ f S U}) ≤ ε / t := by
  intro n δ z f μ hz
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by unfold n; omega)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let p := (k : ℝ) / n
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hn0).mpr (by unfold n; exact_mod_cast hk)
  have hm : ↑n * p = (k : ℝ) := mul_div_cancel₀ _ hn0.ne'
  have hz' : K * log (↑n / δ) = z := by
    rw [show (↑n : ℝ) / δ = ↑n * (↑n + 1) / ε by unfold δ; field_simp]
  have hnn (S : Finset (Site L)) (U : Gates L d) : 0 ≤ f S U :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have hi (S : Finset (Site L)) : Integrable (f S) μ :=
    maskTV_integrable L d _ _ S
  have havg : uniformMean k (fun S => ∫ U, f S U ∂μ) ≤ ε := by
    have hb := h L δ p hn hδ hδ' hp hp' (by rw [hz', hm]; exact hz)
    rw [hz'] at hb
    have he : roundedTV L d (window L z) (coinBits n δ) p =
        fun U => ∑ S, maskWeight p S * f S U := by
      funext U
      simp only [f, maskTV, seedLaw_eq, roundedTV]
    rw [he] at hb
    change (∫ U, (∑ S, maskWeight p S * f S U) ∂μ) ≤ δ at hb
    rw [integral_finset_sum _ fun S _ => (hi S).const_mul _] at hb
    simp_rw [integral_const_mul] at hb
    apply (condition_on_count (n := n) (by simp [n, Site]) hp hp' hk hm
      (fun S => integral_nonneg (hnn S))).trans
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans
      (mul_div_cancel₀ ε (by positivity : (↑n : ℝ) + 1 ≠ 0)).le
  refine ⟨havg, fun t ht => (le_div_iff₀ ht).mpr ?_⟩
  apply le_trans _ havg
  unfold uniformMean
  rw [div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro S _
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (hnn S)) (hi S) t

/-- Fixed-count corollary for uniform finite words, with no assumed error estimate. -/
theorem concrete_fixed_count :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L k : ℕ) (ε : ℝ), 2 ≤ L * L → k ≤ L * L → 0 < ε → ε ≤ 1 →
        let n := L * L
        let δ := ε / (↑n + 1)
        let z := K * log (↑n * (↑n + 1) / ε)
        let f := maskTV L d (window L z) (coinBits n δ)
        let μ := circuitHaar (Fin (circuitEdges L d).length)
        z ≤ k →
        uniformMean k (fun S => ∫ U, f S U ∂μ) ≤ ε ∧
          ∀ t : ℝ, 0 < t → uniformMean k (fun S => μ.real {U | t ≤ f S U}) ≤ ε / t := by
  obtain ⟨d₀, h16, h⟩ := concrete_dyadic_retained
  refine ⟨d₀, h16, fun d hd => ?_⟩
  obtain ⟨K, hK, hbound⟩ := h d hd
  exact ⟨K, hK, fun _ _ _ hn hk hε hε' => fixed_count_dyadic hbound hn hk hε hε'⟩

end
end Paper.Seeded.Consequences
