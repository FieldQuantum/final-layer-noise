import Paper.NewFixedProgram
import Paper.CyclePrecisionWitness
import Paper.AccuracyScan

/-!
# The arXiv S6 sampling corollary with multiplier n+1

The adjusted tolerance is ε/(n+1). The independent comparison uses
inclusion probability k/n. Conditioning only enters the proof, and the
actual program can receive different valid entry replies for every mask.
-/
set_option autoImplicit false
namespace Paper.NewFixed
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision Paper.OracleInput Paper.FixedCount
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
open Paper.AccuracyInput (Represents first_exists budget)
variable {σ : ℕ → Fin 4} {L d K M J T j k n : ℕ} {ε C c Z : ℝ}

/-- The logarithm can absorb both the conditioning factor and the factor
two in the sharp physical threshold, uniformly even for n = 1. -/
theorem rate (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1) (hZ : 0 < Z)
    (hz : ∀ t : ℝ, 0 < t → t ≤ 1 → log (4*C/t)/c ≤ Z * log (2/t))
    (hr : 2 * Z * log (n * ((n:ℝ)+1) / ε) ≤ k) :
    log (4*C/(ε/((n:ℝ)+1)))/c ≤ k := by
  let τ := ε/((n:ℝ)+1)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < τ := by unfold τ; positivity
  have ht : τ ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₁ : log 2 ≤ log (n / τ) := log_le_log (by norm_num)
    ((le_div_iff₀ hp).mpr (by linarith))
  have h₂ : log (1 / τ) ≤ log (n / τ) := log_le_log (by positivity)
    (div_le_div_of_nonneg_right hn' hp.le)
  refine (hz τ hp (by linarith)).trans (le_trans ?_ hr)
  have hy : (n:ℝ) / τ = n*((n:ℝ)+1) / ε := div_div_eq_mul_div _ _ _
  rw [← hy, show (2:ℝ) / τ = 2*(1/τ) by ring,
    log_mul (by norm_num) (by positivity), mul_comm 2 Z, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hZ.le

/-- Independent and fixed-count averages of the same integrable
majorant. Both statements include the endpoint k = n. -/
theorem condition (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hL : 1 ≤ L) (hk : k ≤ L*L) (he : 0 < ε) (hm : 1 ≤ ε * ↑(M*(L*L)^J))
    (hr : log (4*C/(ε/((↑(L*L):ℝ)+1)))/c ≤ k) :
    let n := L*L
    let μ := productHaar (Index σ L d)
    let f := fun S => ∫ X, keptBound σ L d K (reciprocal L M J) S X ∂μ
    (∑ S, maskWeight ((k:ℝ)/n) S * f S) ≤ ε / ((n:ℝ)+1) ∧
    uniformMean k f ≤ ε := by
  intro n μ f
  let p := (k:ℝ)/n
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hn).mpr (by unfold n; exact_mod_cast hk)
  have hnp : (n:ℝ)*p = k := mul_div_cancel₀ _ hn.ne'
  have hw := keptBound_average h hK hL hp hp' (by positivity : 0 < ε / ((n:ℝ)+1))
    (sufficient L hm) (hr.trans_eq hnp.symm)
  have hf (S) : 0 ≤ f S := integral_nonneg (keptBound_nonneg _ _ _ _ _ _)
  refine ⟨hw,?_⟩
  apply (condition_on_count (by simp [Site,n] : Fintype.card (Site L) = n)
    hp hp' hk hnp hf).trans
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans
    (mul_div_cancel₀ ε (by positivity)).le

/-- The output TV is computed from all tapes before the mask average.
Only replies on the specified cardinality class need to be valid. -/
def Mean (d K : ℕ) (D : ℝ) : Prop :=
  ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ {L k M J T j : ℕ} {ε : ℝ},
    1 ≤ L → k ≤ L*L → 0 < ε → ε ≤ 1 → 1 ≤ ε * ↑(M*(L*L)^J) →
    D * log ((↑(L*L):ℝ)*(↑(L*L)+1)/ε) ≤ k →
    ∀ o : Finset (Site L) → Ensemble σ L d → Service σ L d,
      (∀ S, S.card = k → Service.RegularEntries (o S)) →
      (∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) →
      let μ := productHaar (Index σ L d)
      let F := fun S X => error (o S X) K M J S X
      (∀ S, S.card = k → Measurable (F S) ∧ Integrable (F S) μ) ∧
      uniformMean k (fun S => ∫ X, F S X ∂μ) ≤ ε

theorem mean_of_scale (hK : WidthConstant C c K) (hZ : 0 < Z)
    (hz : ∀ t : ℝ, 0 < t → t ≤ 1 → log (4*C/t)/c ≤ Z * log (2/t))
    (h : ∀ {σ : ℕ → Fin 4}, Cyclic σ → GroupAssembly.Scale σ d C c) :
    Mean d K (2*Z) := by
  intro σ hσ L k M J T j ε hL hk he he' hm hr o ho hu μ F
  let m := reciprocal L M J
  let A := allowance d T j (L*L) m
  have hF (S : Finset (Site L)) (hS : S.card = k) :
      Measurable (F S) ∧ Integrable (F S) μ ∧
        (∫ X, F S X ∂μ) ≤ ∫ X, keptBound σ L d K m S X ∂μ := by
    simp only [F,error_eq,fun X => (hu S hS X).loss_eq]
    have hmz := (ho S hS).measurable m
    exact ⟨keptError_measurable A K m S hmz,
      keptError_integrable K S hmz (fun X => (hu S hS X).available m)⟩
  have bound := condition (h hσ) hK hL hk he hm
    (rate (Nat.mul_pos hL hL) he he' hZ hz hr)
  refine ⟨fun S hS => ⟨(hF S hS).1,(hF S hS).2.1⟩,le_trans ?_ bound.2⟩
  unfold uniformMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun S hS => (hF S (mem_powersetCard.mp hS).2).2.2

theorem mean (hd : 550 ≤ d) :
    ∃ K : ℕ, ∃ D : ℝ, 0 < K ∧ 0 < D ∧ Mean d K D := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hk,hK⟩ := width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hz
  exact ⟨K,2*Z,hk,by positivity,mean_of_scale hK hZ hz H⟩


/-- Increasing the loss coefficient leaves the same program valid. -/
theorem Mean.mono {D D' : ℝ} (h : Mean d K D) (hD : D ≤ D') : Mean d K D' := by
  intro σ hσ L k M J T j ε hL hk he he' hm hr
  have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast Nat.mul_pos hL hL
  have hp : 1 ≤ (↑(L*L):ℝ)*(↑(L*L)+1)/ε := (le_div_iff₀ he).mpr
    (by nlinarith)
  exact h hσ hL hk he he' hm ((mul_le_mul_of_nonneg_right hD (log_nonneg hp)).trans hr)

def Sampling (d K : ℕ) (D : ℝ) : Prop :=
  ∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L k : ℕ) (ε : ℝ), 1 ≤ L → k ≤ L*L → ∀ he : 0 < ε, ε ≤ 1 →
    D * log ((↑(L*L):ℝ)*(↑(L*L)+1)/ε) ≤ k →
    ∀ (o : Finset (Site L) → Ensemble σ L d → Service σ L d),
    (∀ S, S.card = k → Service.RegularEntries (o S)) →
    (∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) →
    ∀ (b : ℕ → Bool) (hb : Represents b ε),
      let r := AccuracyInput.read b (first_exists hb he)
      let μ := productHaar (Index σ L d)
      let F := fun S X => error (o S X) K r.1 0 S X
      1 ≤ ε * r.1 ∧ (r.1:ℝ) ≤ 2 / ε ∧
      (∀ S, S.card = k → Measurable (F S) ∧ Integrable (F S) μ) ∧
      uniformMean k (fun S => ∫ X, F S X ∂μ) ≤ ε ∧
      ∀ S : Finset (Site L), S.card = k → ∀ X (s : Seed r.1 0 S),
        r.2 + (run (o S X) K r.1 0 S s).2 ≤ B*(L*L+r.1+1)^q

/-- The scanner, mask header and retained sampler are all charged. -/
theorem sampling_of_mean {D : ℝ} (h : Mean d K D) : Sampling d K D := by
  intro T j
  obtain ⟨B,q,ht⟩ := runtime d K T j 0
  refine ⟨40+B,q+2,?_⟩
  intro σ hσ L k ε hL hk he he' hr o ho hu b hb r μ F
  obtain ⟨hm,hM,_,hs⟩ := budget hb he (first_exists hb he)
  have hm' : 1 ≤ ε * ↑(r.1*(L*L)^0) := by simpa only [pow_zero,mul_one] using hm
  obtain ⟨hi,hf⟩ := h hσ hL hk he he' hm' hr o ho hu
  refine ⟨hm,hM,hi,hf,?_⟩
  intro S hS X s
  have ha : r.2 ≤ 40*(r.1+1)^2 := hs
  rw [Nat.add_mul]
  refine Nat.add_le_add (ha.trans ?_) ((ht _ _ (hu S hS X) S s).trans ?_)
  · gcongr <;> omega
  · gcongr <;> omega

/-- S6, with the n+1 conditioning factor and actual binary input. -/
theorem sampling (hd : 550 ≤ d) :
    ∃ K : ℕ, ∃ D : ℝ, 0 < K ∧ 0 < D ∧ Sampling d K D := by
  obtain ⟨K,D,hK,hD,H⟩ := mean hd
  exact ⟨K,D,hK,hD,sampling_of_mean H⟩

/-- The admissible service class includes a measurable reply rule. -/
theorem witness (σ : ℕ → Fin 4) (L d : ℕ) :
    ∃ o : Finset (Site L) → Ensemble σ L d → Service σ L d,
      (∀ S, Service.RegularEntries (o S)) ∧
      (∀ S X, (o S X).Entries (embed X) 16 1) :=
  ⟨fun _ X => Service.selection (embed X) 0,
    fun _ => (Service.selection_regular 0).entries,
    fun _ X => (Service.selection_model (embed X) le_rfl zero_le_one).entries⟩

end Paper.NewFixed
