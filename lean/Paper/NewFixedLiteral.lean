import Paper.NewFixedSweep

/-!
# A common coefficient for both statements and the extra rows in S6

The coefficient D = 4 K is chosen before the accuracy, cardinality and
circuit size. It covers the printed logarithmic thresholds and the
increase in the computed integer proposal before the full-history test.
-/
set_option autoImplicit false
namespace Paper.NewFixed
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision Paper.OracleInput Paper.FixedCount
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
variable {σ : ℕ → Fin 4} {L d K M J T j k n : ℕ} {ε τ A : ℝ}

theorem digital_overhead (hn : 1 ≤ n) (M K : ℕ) :
    K * scale n (M*(n+1)) ≤ K * scale n M + ⌈4*(K:ℝ)*log ((n:ℝ)+1)⌉₊ := by
  let r := (n+1).log2
  have hs : scale n (M*(n+1)) ≤ scale n M + (r+1) := by
    by_cases h : n*(M*(n+1)) = 0
    · simp only [scale,h,Nat.log2_zero]
      omega
    apply Nat.succ_le_of_lt
    rw [Nat.log2_lt h,pow_add,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self Nat.lt_log2_self
  have hp : (2:ℝ)^r ≤ (n:ℝ)+1 := by
    exact_mod_cast Nat.log2_self_le (Nat.succ_ne_zero n)
  have hu := log_le_log (by positivity) hp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlo := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ (n:ℝ)+1 by linarith)
  have hl : (1:ℝ)/2 ≤ log 2 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at hh
    linarith
  rw [log_pow] at hu
  have hr : (r:ℝ)+1 ≤ 4*log ((n:ℝ)+1) := by
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r)]
  refine (Nat.mul_le_mul_left K hs).trans ?_
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm 4,mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

/-- The implemented proposal dominates the S4 shift threshold, or the
whole prefix is retained. -/
theorem width_dichotomy (hn : 1 ≤ L*L) (ht : 0 < τ) (hm : 1 ≤ τ * M)
    (hA : 0 < A) (ha : A ≤ K) :
    let w := rows L K M
    w = L ∨ w ≤ L/4 ∧ A * log (↑(L*L)/τ) ≤ w := by
  simp only [rows]
  split
  · refine Or.inr ⟨by assumption,?_⟩
    rw [Nat.cast_mul K]
    exact (mul_le_mul_of_nonneg_left (log_le_scale hn ht hm) hA.le).trans
      (mul_le_mul_of_nonneg_right ha (by positivity))
  · exact Or.inl rfl

theorem from_shifts (hd : 550 ≤ d) :
    ∃ K : ℕ, 0 < K ∧ Mean d K (4*K) := by
  obtain ⟨A,hA,H⟩ := NewBand.mean_width hd
  let K := ⌈A⌉₊
  have hK : A ≤ K := Nat.le_ceil _
  have hk' : 0 < K := Nat.ceil_pos.mpr hA
  refine ⟨K,hk',?_⟩
  intro σ hσ L k M J T j ε hL hk he he' hm hr o ho hu μ F
  let n := (↑(L*L):ℝ)
  let τ := ε/(n+1)
  let γ := (k:ℝ)/n
  let w := rows L K (reciprocal L M J)
  have hn : 1 ≤ L*L := Nat.mul_pos hL hL
  have hn' : 1 ≤ n := by unfold n; exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hp : 0 ≤ γ := by unfold γ; positivity
  have hp' : γ ≤ 1 := (div_le_one hn0).mpr (by unfold n; exact_mod_cast hk)
  have htK : A * log (n/τ) ≤ n*γ := by
    have hl : 0 ≤ log (n/τ) := log_nonneg ((le_div_iff₀ ht).mpr (by linarith))
    have hu := mul_le_mul_of_nonneg_right (show A ≤ 4*K by linarith) hl
    rw [show n / τ = n*(n+1)/ε from div_div_eq_mul_div _ _ _] at hu
    rw [show n*γ = k from mul_div_cancel₀ _ hn0.ne',
      show n / τ = n*(n+1)/ε from div_div_eq_mul_div _ _ _]
    exact hu.trans hr
  have hG : Integrable (NewBand.cost σ L d w γ) μ ∧
      (∫ X, NewBand.cost σ L d w γ X ∂μ) ≤ τ/2 := by
    rcases Nat.eq_or_lt_of_le hn with hn1|hn2
    · have hw : w = L := by
        have hsmall : L = 1 := by nlinarith
        have hb := Nat.mul_pos hk' (scale_pos (L*L) (reciprocal L M J))
        exact if_neg (show ¬K * scale (L*L) (reciprocal L M J) ≤ L/4 by omega)
      rw [hw,NewBand.cost_full]
      exact ⟨integrable_const _,by simpa using (half_pos ht).le⟩
    · exact H hσ L w γ τ hn2 hp hp' ht ht' htK
        (width_dichotomy hn ht (sufficient L hm) hA hK)
  obtain ⟨hi,hf⟩ := integrated (K := K) hL hk he hm o ho hu hG.1 hG.2
  exact ⟨hi,hf.trans (by linarith)⟩

/-- Both arXiv conclusions via exactly the S6 spin-shift proof. -/
theorem literal (hd : 550 ≤ d) :
    ∃ K : ℕ, 0 < K ∧
      Sampling d K (4*K) ∧
      (∀ a b : ℝ, 0 < a → 0 < b → Confidence d K (4*K) a b) ∧
      ∀ n M : ℕ, 1 ≤ n →
        K * scale n (M*(n+1)) ≤ K * scale n M + ⌈4*(K:ℝ)*log ((n:ℝ)+1)⌉₊ := by
  obtain ⟨K,hK,H⟩ := from_shifts hd
  exact ⟨K,hK,sampling_of_mean H,
    fun _ _ ha hb => confidence_of_mean (by positivity) H ha hb,
    fun _ M hn => digital_overhead hn M K⟩

end Paper.NewFixed
