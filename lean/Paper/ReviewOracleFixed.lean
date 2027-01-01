import Paper.LiteralScale
import Paper.ReviewOracleSampling
import Paper.ReviewOracleRates
import Paper.ReviewOracleBinomial
import Paper.GroupChainSweep

/-!
# Supplied-mask proof with the factor printed in S6

The original factor works as well as the sharper one used by drawFixed.
The deterministic two-order bound below applies to the law counted over
binary seeds and to every valid reply, before any average over masks.
-/
set_option autoImplicit false
namespace Paper.ReviewOracle
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.Sampler
open Paper.CycleCircuit Paper.CyclePrecision Paper.OracleInput Paper.GroupOrder
open Paper.SpecialUnitary (embed productHaar)
open Paper.FixedCount
variable {σ : ℕ → Fin 4} {L d K M T j k N D : ℕ} {C c ε : ℝ}

theorem implemented_band (P : Partition L N D) {X : Ensemble σ L d} {o : Service σ L d}
    (hu : o.Entries (embed X) T j) (hε : 0 < ε) (hM : 1 ≤ ε*M)
    (K : ℕ) (S : Finset (Site L)) :
    let p := born σ L d (embed X)
    let R := univ \ S
    let w := rows L K M
    o.loss K M S X ≤ (1/2) * ∑ i ∈ R,
      (GroupChain.blockShift p R P w i + GroupChain.rowShift p R P w i) + ε/4 + ε/8 := by
  intro p R w
  have ht := GroupChain.rowSampler_tv P (born_nonneg σ L d (embed X))
    (born_sum σ L d (embed X)) R w
  rw [hu.loss_eq K M S]
  apply (keptError_le (hu.available M) K S).trans
  unfold keptBound
  dsimp only
  rw [sum_add_distrib]
  unfold p R w at *
  have hb := coin_budget (L*L) hε hM
  simp only [div_eq_mul_inv] at hb
  rw [div_eq_mul_inv (2:ℝ)]
  linarith only [ht,hb,hε]

theorem numerical_rate (hc : 0 < c) (hC : 1 ≤ C) (hε : 0 < ε)
    (h : 4*C*(4*k+2)*exp (-c*k) ≤ ε) :
    log (4*C/(ε/(4*k+2)))/c ≤ k := by
  have hp := zero_lt_one.trans_le hC
  rw [div_le_iff₀ hc,log_le_iff_le_exp (by positivity),div_div_eq_mul_div,
    div_le_iff₀ hε,mul_comm (k:ℝ),mul_comm _ ε]
  rwa [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h

theorem original_request (hM : 1 ≤ ε*M) (k : ℕ) :
    1 ≤ ε/(4*k+2) * ↑(M*(4*k+2)) := by
  push_cast
  rw [mul_comm (M:ℝ),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact hM

theorem original_mean (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hL : 1 ≤ L) (hk : k ≤ L*L) (hε : 0 < ε) (hM : 1 ≤ ε*M)
    (hr : 4*C*(4*k+2)*exp (-c*k) ≤ ε) :
    let μ := productHaar (Index σ L d)
    let m := M*(4*k+2)
    let W := worstKept σ L d K m
    let f := fun S => ∫ X, W S X ∂μ
    let p := (k:ℝ)/↑(L*L)
    (∀ S, Integrable (W S) μ) ∧
    (∑ S, maskWeight p S * f S) ≤ ε/(4*k+2) ∧ uniformMean k f ≤ ε := by
  intro μ m W f p
  have hn : 0 < (↑(L*L):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hk)
  have hm : (↑(L*L):ℝ)*p = k := mul_div_cancel₀ _ hn.ne'
  have hi := keptBound_average h hK hL hp hp' (by positivity : 0 < ε/(4*k+2))
    (original_request hM k) ((numerical_rate h.pos h.large hε hr).trans_eq hm.symm)
  have hf (S) : 0 ≤ f S :=
    integral_nonneg fun X => (keptContribution_bounds K m S default X).1.trans
      (keptContribution_le K m S default X)
  have hw : (∑ S, maskWeight p S * f S) ≤ ε/(4*k+2) := by
    apply le_trans _ hi
    exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
      (worstKept_integrable σ L d K m S).2
      (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))
  refine ⟨fun S => (worstKept_integrable σ L d K m S).1,hw,?_⟩
  have hm' := (div_le_iff₀ (by positivity)).mp (markov_count hp hp' hk hm).2.2
  rw [mul_comm] at hm'
  apply (condition_of_mass (by simp [Site] : Fintype.card (Site L) = L*L)
    hp hp' hk (by positivity) hm' hf).trans
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans
    (mul_div_cancel₀ ε (by positivity)).le

/-- Sampling time when the caller supplies the original precision
parameter. It grows only polynomially in the base reciprocal. -/
theorem original_runtime (d K T j : ℕ) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4} {L k M : ℕ} (U : Gates σ L d)
      (o : Service σ L d), o.Entries U T j → k ≤ L*L →
      let m := M*(4*k+2)
      ∀ R (s : KeptTape R m), o.timeRetained K m R s ≤ B*(L*L+M+1)^q := by
  obtain ⟨B,q,ht⟩ := service_polynomial d K T j
  refine ⟨B*4^q,2*q,?_⟩
  intro σ L k M U o ho hk m R s
  apply ((ho.timeRetained_le _ _ R s).trans (ht _ _)).trans
  rw [Nat.mul_assoc B,pow_mul,← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold m
  nlinarith [Nat.mul_le_mul_left M hk]

/-- The numerical argument using exactly ε/(4k+2). Its expectation
uses a supremum over legal transcripts separately for each mask and
circuit. In particular, the gate service can depend on both. -/
theorem original_fixed (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      ∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ →
      ∀ {L k M : ℕ} {ε : ℝ}, 1 ≤ L → k ≤ L*L → 0 < ε → ε ≤ 1 →
        1 ≤ ε*M → Z*log (2/ε) ≤ k →
        let μ := productHaar (Index σ L d)
        let m := M*(4*k+2)
        let W := worstKept σ L d K m
        (∀ S, Integrable (W S) μ) ∧
        uniformMean k (fun S => ∫ X, W S X ∂μ) ≤ ε ∧
        ∀ (X : Ensemble σ L d) (o : Service σ L d), o.Entries (embed X) T j →
          ∀ S, o.loss K m S X ≤ W S X ∧ ∀ s : KeptTape (univ \ S) m,
            o.timeRetained K m (univ \ S) s ≤ B*(L*L+M+1)^q := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hk,hK⟩ := width_constant hc C
  obtain ⟨_,Z,hZ,hz⟩ := scale_condition hc hC
  refine ⟨K,Z,hk,hZ,?_⟩
  intro T j
  obtain ⟨B,q,hcost⟩ := original_runtime d K T j
  refine ⟨B,q,?_⟩
  intro σ hσ L k M ε hL hk' he he' hm hr μ m W
  have hp := hz k ε (Nat.cast_nonneg _) he he'
  obtain ⟨hi,_,ha⟩ := original_mean (H hσ) hK hL hk' he hm (hp.2 (hp.1.trans hr))
  refine ⟨hi,ha,?_⟩
  intro X o ho S
  refine ⟨?_,hcost _ _ ho hk' _⟩
  rw [ho.loss_eq]
  exact keptError_le_worst (ho.available _) _ _

/-- The original request also increases the proposed row count, gate
precision and transition precision by at most logarithmic amounts. -/
theorem original_overhead (n k M d K : ℕ) (hk : k ≤ n) :
    let u := (n+1).log2+3
    let m := M*(4*k+2)
    K*scale n m ≤ K*scale n M + K*u ∧
    request d n m ≤ request d n M + u ∧ bits n m ≤ bits n M + u := by
  intro u m
  have hp : 4*k+2 < 2^u := by
    have hh := Nat.lt_log2_self (n := n+1)
    unfold u
    rw [show (n+1).log2+3=(n+1).log2+1+2 by omega,pow_add]
    omega
  have hs : scale n m ≤ scale n M + u := by
    by_cases hz : n*m = 0
    · simp only [scale,hz,Nat.log2_zero]
      omega
    apply Nat.succ_le_of_lt
    rw [Nat.log2_lt hz,pow_add]
    unfold m
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self hp
  refine ⟨by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hs,?_⟩
  unfold request CycleColumns.precisionAt bits
  omega

end Paper.ReviewOracle
