import Paper.ReviewS8squareDecay
import Paper.SharpModel

/-!
# The spin-shift budget in the basic sweep

The arXiv proof uses the sum of conditional prediction errors in both S4 and
S6. The reverse prefix estimate controls each term by the retained error.
Summing over the actual sites yields the required bound on the full hybrid
sum, even on masks with no retained sites.
-/
set_option autoImplicit false
namespace Paper.NewBand
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.SpecialUnitary (embed productHaar SU4)
open Paper.ReviewS8square (maskShift mean_shift)
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {σ : ℕ → Fin 4} {L d w : ℕ} {γ C c ε : ℝ}

def cost (σ : ℕ → Fin 4) (L d w : ℕ) (γ : ℝ) (U : Index σ L d → SU4) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S *
    ((∑ i ∈ univ \ S, deltaSite (born σ L d (embed U)) (univ \ S) w i) / 2)

theorem cost_eq (σ : ℕ → Fin 4) (L d w : ℕ) (γ : ℝ) (U : Index σ L d → SU4) :
    cost σ L d w γ U = (∑ i : Site L, maskShift σ d w γ i U) / 2 := by
  unfold cost maskShift
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  have he : (∑ i ∈ univ \ S, deltaSite (born σ L d (embed U)) (univ \ S) w i) =
      ∑ i : Site L, deltaSite (born σ L d (embed U)) (univ \ S) w i := by
    exact sum_subset (subset_univ _) (fun i _ hi => by rw [deltaSite,if_neg hi])
  rw [he]

theorem cost_full (σ : ℕ → Fin 4) (L d : ℕ) (γ : ℝ) :
    cost σ L d L γ = fun _ => 0 := by
  have hw (s : Site L) : windowOf L s = pastOf s := by
    apply filter_true_of_mem
    intro j _
    have := s.1.2
    omega
  funext U
  simp [cost,deltaSite,retainedWindow,hw]

/-- The mask-law sum is integrated over the original product SU(4) law. -/
theorem mean_cost (h : GroupAssembly.Scale σ d C c) (hL : 1 ≤ L)
    (hw : w ≤ L / 4) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    let n := (↑(L*L) : ℝ)
    let μ := productHaar (Index σ L d)
    Integrable (cost σ L d w γ) μ ∧
      (∫ U, cost σ L d w γ U ∂μ) ≤ 2*C*n*(n*exp (-c*w)+exp (-c*(n*γ))) := by
  intro n μ
  have hsum (i : Site L) := mean_shift h hL hw h0 h1 i
  have hint (i : Site L) (_ : i ∈ (univ : Finset (Site L))) :
      Integrable (maskShift σ d w γ i) μ := (hsum i).1
  rw [show cost σ L d w γ = fun U => (∑ i : Site L, maskShift σ d w γ i U) / 2 from
    funext (cost_eq σ L d w γ)]
  refine ⟨(integrable_finset_sum _ hint).div_const _,?_⟩
  rw [integral_div,integral_finset_sum _ hint]
  refine (div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => (hsum i).2.2)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [sum_const,card_univ,show Fintype.card (Site L) = L*L by simp [Site],nsmul_eq_mul]
  unfold n
  ring

/-- One constant works for both logarithmic thresholds, chosen
independently of the size and tolerance. -/
theorem basic_coefficient (hC : 1 ≤ C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ε : ℝ, 2 ≤ n → 0 < ε → ε ≤ 1 →
      log (4*(2*C*n)*n/ε)/c ≤ K*log (n/ε) ∧
      log (4*(2*C*n)/ε)/c ≤ K*log (n/ε) := by
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 8*C) (by linarith) hc
  refine ⟨2*Z,by positivity,?_⟩
  intro n t hn ht ht'
  have hp : 0 < n := by linarith
  have hC' : 0 < C := by linarith
  have he : 2*t/n^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have h := hz (2*t/n^2) (by positivity) he
  rw [show 2*(8*C)/(2*t/n^2) = 4*(2*C*n)*n/t by field_simp; ring,
      show 2/(2*t/n^2) = n^2/t by field_simp; ring] at h
  have hm : n^2/t ≤ (n/t)^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hmain := h.trans (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) hm) hZ.le)
  rw [log_pow] at hmain
  norm_num at hmain
  have hbudget : log (4*(2*C*n)*n/t)/c ≤ 2*Z*log (n/t) := by
    exact hmain.trans_eq (by ring)
  refine ⟨hbudget,le_trans ?_ hbudget⟩
  apply div_le_div_of_nonneg_right _ hc.le
  apply log_le_log (by positivity)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith)) ht.le

/-- At the chosen width the expected half-sum of spin shifts is at most
half the requested error. This also covers a wider implemented window
within the short regime, or the exact full-history branch. -/
theorem mean_width (hd : 550 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L w : ℕ) (γ ε : ℝ), 2 ≤ L*L → 0 ≤ γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
      let n := (↑(L*L) : ℝ)
      let μ := productHaar (Index σ L d)
      K*log (n/ε) ≤ n*γ →
      (w = L ∨ w ≤ L/4 ∧ K*log (n/ε) ≤ w) →
      Integrable (cost σ L d w γ) μ ∧ (∫ U, cost σ L d w γ U ∂μ) ≤ ε/2 := by
  obtain ⟨A,b,hA,hb,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hK,h⟩ := basic_coefficient hA hb
  refine ⟨K,hK,?_⟩
  intro τ hτ l u g e hl hg hg' he he' n μ hμ hu
  rcases hu with rfl|⟨hu,hu'⟩
  · rw [cost_full]
    exact ⟨integrable_const _, by simpa using (half_pos he).le⟩
  have hn : 2 ≤ n := by unfold n; exact_mod_cast hl
  have hL : 1 ≤ l := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  obtain ⟨hi,hm⟩ := mean_cost (H hτ) hL hu hg hg'
  obtain ⟨hw,hr⟩ := h n e hn he he'
  have hp : 0 < A := by linarith
  have hn' : 0 < n := by linarith
  exact ⟨hi,hm.trans (BandAudit.precision hn' hb (by positivity) he
    (hw.trans hu') (hr.trans hμ))⟩

theorem mean_log (hd : 550 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L : ℕ) (γ ε : ℝ), 2 ≤ L*L → 0 ≤ γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
      let n := (↑(L*L) : ℝ)
      let μ := productHaar (Index σ L d)
      let w := AdaptiveWindow.window L (K*log (n/ε))
      K*log (n/ε) ≤ n*γ →
      Integrable (cost σ L d w γ) μ ∧ (∫ U, cost σ L d w γ U ∂μ) ≤ ε/2 := by
  obtain ⟨K,hK,h⟩ := mean_width hd
  refine ⟨K,hK,?_⟩
  intro τ hτ l g e hl hg hg' he he' n μ w hμ
  refine h hτ l w g e hl hg hg' he he' hμ ?_
  unfold w AdaptiveWindow.window
  split
  · exact Or.inr ⟨by assumption, Nat.le_ceil _⟩
  · exact Or.inl rfl

end
end Paper.NewBand
