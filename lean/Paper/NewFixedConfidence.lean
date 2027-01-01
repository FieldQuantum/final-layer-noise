import Paper.NewFixed

/-!
# The main-text ideal marginal corollary

The same depth coefficient works in the S6 mean theorem and in the
printed confidence threshold with a+b+3. Only the natural ceiling of
a+b enters the sampler. The probability is over an independent uniform
cardinality class and the Haar circuit. The sampler's random tape has
already been integrated into its output law.
-/
set_option autoImplicit false
namespace Paper.NewFixed
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision Paper.OracleInput Paper.FixedCount
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
variable {σ : ℕ → Fin 4} {L d K M J T j k n : ℕ} {a b D t : ℝ}

theorem confidence_rate (hn : 2 ≤ n) (hD : 0 < D)
    (hr : D*(a+b+3)*log n ≤ k) :
    D * log ((n:ℝ)*(n+1)/((n:ℝ)^(-(a+b)))) ≤ k := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl := log_le_log (show (0:ℝ) < n+1 by positivity)
    (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hl
  apply le_trans _ hr
  rw [log_div (by positivity) (by positivity),log_mul hp.ne' (by positivity),log_rpow hp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD.le
  push_cast at hl
  linarith

/-- Markov's inequality with a strict failure threshold on the actual TV. -/
theorem markov (ht : 0 < t)
    (o : Finset (Site L) → Ensemble σ L d → Service σ L d)
    (hi : ∀ S, S.card = k → Integrable (fun X => error (o S X) K M J S X)
      (productHaar (Index σ L d))) :
    let μ := productHaar (Index σ L d)
    let F := fun S X => error (o S X) K M J S X
    uniformMean k (fun S => μ.real {X | t < F S X}) ≤
      uniformMean k (fun S => ∫ X, F S X ∂μ) / t := by
  intro μ F
  apply (le_div_iff₀ ht).mpr
  unfold uniformMean
  rw [div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun S hs => ?_
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := μ) (show {X | t < F S X} ⊆ {X | t ≤ F S X}
        from fun X hx => (show t < F S X from hx).le)) ht.le).trans
  exact mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => div_nonneg
      (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
    (hi S (mem_powersetCard.mp hs).2) t

/-- The good and bad events partition the mask and circuit space. -/
theorem success (hk : k ≤ L*L)
    (F : Finset (Site L) → Ensemble σ L d → ℝ)
    (hf : ∀ S, S.card = k → Measurable (F S)) (t : ℝ) :
    let μ := productHaar (Index σ L d)
    uniformMean k (fun S => μ.real {X | F S X ≤ t}) +
      uniformMean k (fun S => μ.real {X | t < F S X}) = 1 := by
  intro μ
  have hpos : 0 < ((Fintype.card (Site L)).choose k:ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by simpa [Site] using hk))
  unfold uniformMean
  rw [← add_div,← sum_add_distrib,div_eq_iff hpos.ne',one_mul]
  refine (sum_congr rfl (g := fun _ => (1:ℝ)) fun S hs => ?_).trans ?_
  · have hm := measurableSet_le (hf S (mem_powersetCard.mp hs).2) (measurable_const (a := t))
    have he := measureReal_add_measureReal_compl (μ := μ) hm
    rw [measureReal_univ_eq_one] at he
    simpa only [Set.compl_setOf,not_le] using he
  · simp [card_powersetCard]

def Confidence (d K : ℕ) (D a b : ℝ) : Prop :=
  ∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L k : ℕ), 1 ≤ L → k ≤ L*L → D*(a+b+3)*log ↑(L*L) ≤ k →
    ∀ o : Finset (Site L) → Ensemble σ L d → Service σ L d,
    (∀ S, S.card = k → Service.RegularEntries (o S)) →
    (∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) →
    let n := L*L
    let J := ⌈a+b⌉₊
    let μ := productHaar (Index σ L d)
    let F := fun S X => error (o S X) K 1 J S X
    (∀ S, S.card = k → Measurable (F S)) ∧
    uniformMean k (fun S => μ.real {X | (n:ℝ)^(-a) < F S X}) ≤ (n:ℝ)^(-b) ∧
    1 - (n:ℝ)^(-b) ≤ uniformMean k (fun S => μ.real {X | F S X ≤ (n:ℝ)^(-a)}) ∧
    ∀ S : Finset (Site L), S.card = k → ∀ X (s : Seed 1 J S),
      (run (o S X) K 1 J S s).2 ≤ B*(n+1)^q

theorem confidence_of_mean (hD : 0 < D) (h : Mean d K D) (ha : 0 < a) (hb : 0 < b) :
    Confidence d K D a b := by
  intro T j
  obtain ⟨B,q,ht⟩ := runtime d K T j ⌈a+b⌉₊
  refine ⟨B*2^q,q,?_⟩
  intro σ hσ L k hL hk hr o ho hu n J μ F
  have hm (S : Finset (Site L)) (hS : S.card = k) : Measurable (F S) := by
    simp only [F,error_eq,fun X => (hu S hS X).loss_eq]
    exact keptError_measurable _ _ _ _ ((ho S hS).measurable _)
  have hn : 1 ≤ n := Nat.mul_pos hL hL
  have hf : uniformMean k (fun S => μ.real {X | (n:ℝ)^(-a) < F S X}) ≤ (n:ℝ)^(-b) := by
    rcases Nat.eq_or_lt_of_le hn with hn1|hn2
    · rw [show (n:ℝ)^(-b) = 1 by simp [← hn1]]
      unfold uniformMean
      apply div_le_of_le_mul₀ (by positivity) zero_le_one
      refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => measureReal_le_one)).trans ?_
      simp [card_powersetCard]
    · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hn0 := zero_lt_one.trans_le hn'
      have he : 0 < (n:ℝ)^(-(a+b)) := Real.rpow_pos_of_pos hn0 _
      have he' : (n:ℝ)^(-(a+b)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith)
      have hM : 1 ≤ (n:ℝ)^(-(a+b)) * ↑(1*n^J) := by
        rw [one_mul]
        exact confidence_precision hn
      obtain ⟨hi,hf⟩ := h hσ hL hk he he' hM (confidence_rate hn2 hD hr) o ho hu
      have hp := Real.rpow_pos_of_pos hn0 (-a)
      refine (markov hp o (K := K) (M := 1) (J := J) (k := k)
        (fun S hS => (hi S hS).2)).trans ?_
      refine (div_le_div_of_nonneg_right hf hp.le).trans ?_
      rw [div_le_iff₀ hp,← Real.rpow_add hn0,show -b + -a = -(a+b) by ring]
  refine ⟨hm,hf,sub_le_iff_le_add.mpr ?_,?_⟩
  · exact (success hk F hm ((n:ℝ)^(-a))).symm.le.trans (add_le_add le_rfl hf)
  · intro S hS X s
    apply (ht _ _ (hu S hS X) S s).trans
    rw [Nat.mul_assoc B, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold n; omega) _)

/-- SM Corollary and main Corollary 1 use the same width and loss coefficients. -/
theorem confidence (hd : 550 ≤ d) :
    ∃ K : ℕ, ∃ D : ℝ, 0 < K ∧ 0 < D ∧ Sampling d K D ∧
      ∀ a b : ℝ, 0 < a → 0 < b → Confidence d K D a b := by
  obtain ⟨K,D,hK,hD,H⟩ := mean hd
  exact ⟨K,D,hK,hD,sampling_of_mean H, fun _ _ ha hb => confidence_of_mean hD H ha hb⟩

end Paper.NewFixed
