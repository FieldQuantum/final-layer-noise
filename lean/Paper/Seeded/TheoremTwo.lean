import Paper.Seeded.BandMask
import Paper.Seeded.BandRow
import Paper.Seeded.BandReadout

/-!
# ArXiv Methods Eq. (11a) and Theorem 2, error estimates

All constants are chosen before L, w, γ and the tolerance. The theorem
'comparison' packages the *proved* two site estimates and aggregation.
It is used for the exact row sampler, for local integer draws, and for the
version with a change of gate phases. The latter requires a new pointwise
rounding estimate. This module uses the fixed cycle and Haar U(4) product
measure of Paper.Seeded.Circuit. It makes no computational complexity claim.
-/

set_option autoImplicit false
namespace Paper.Seeded.TheoremTwo
open Finset Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.CoarseGrid Paper.HaarMeasure Paper.Seeded.Sampler
open Paper.Seeded.AdaptiveWindow Paper.Seeded.FinitePrecision Paper.Seeded.GatePrecision Paper.Seeded.ChannelsConcrete
open Paper.Seeded.BandGeometry Paper.Seeded.BandColumns Paper.Seeded.BandScale Paper.Seeded.BandReserve
open Paper.Seeded.BandAggregate Paper.Seeded.BandSum Paper.Seeded.BandAccuracy Paper.Seeded.BandReadout

noncomputable section
variable {d L w : ℕ} {γ c C : ℝ}

/-- Interface shared by the ideal and rounded chain inequalities.
The additive rounding allowance is subtracted from E before use. -/
def ComparisonBound (d : ℕ) (c C : ℝ) : Prop :=
  ∀ (L w : ℕ) (γ E : ℝ), 2 ≤ L → 12 * D d ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 → E ≤ 1 →
    (∀ (g : Site L → ℝ), (∀ i, (∑ S, maskWeight γ S * blockMean L d w i S) ≤ g i) →
      ∀ r : ℝ, (∀ i S, rowMean L d w i S ≤ r) → E ≤ (∑ i, (g i + r)) / 2) →
    E ≤ C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ)))

/-- Only the window term is allowed a size-dependent prefactor. -/
theorem comparison (pair : PairBound d) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ComparisonBound d c C := by
  have hd1 : 1 ≤ d := by omega
  have hm : 0 < blockCap d := pow_pos (D_pos hd1) 2
  obtain ⟨R⟩ := BandTail.rates_exist hm (lam_pos hd1)
  have hc := rate_pos hd1 R
  obtain ⟨A,hA,ha⟩ := aggregate hd1 (amplitude_pos d) hc (corner_pos R).le (corner_lt R)
  refine ⟨rate R/3, A, by positivity, zero_lt_one.trans_le hA, ?_⟩
  intro L w γ E hL hbig hw hg hg' ht h
  refine ha L w γ E hL (blocks_pos hd1 hbig) hg ht
    (h _ (BandMask.block_bound pair hd hbig hw hg hg' R) _ ?_)
  intro i S
  refine (BandRow.row_bound pair hd1 hbig hw (univ \ S) i).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (rate_le R)) (by positivity)))
    (by positivity)) (by positivity)

/-- Small lattices can lack a coarse grid. A depth-only enlargement of
the constant covers every such lattice by the probability bound. -/
theorem small_grid (hc : 0 < c) (hL : 2 ≤ L) (hs : L < 12 * D d)
    (hw : w ≤ L / 4) (γ : ℝ) :
    1 ≤ max C (exp (c * ↑(12 * D d))) *
      (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ))) := by
  have hw' : (w:ℝ) ≤ ↑(12 * D d) := by exact_mod_cast (show w ≤ 12 * D d by omega)
  have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast (show 1 ≤ L*L by nlinarith)
  have hx : 1 ≤ exp (c * ↑(12 * D d)) * exp (-c*w) := by
    rw [← exp_add, one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left hw' hc.le]
  exact hx.trans (mul_le_mul (le_max_right _ _)
    ((le_mul_of_one_le_left (exp_pos _).le hn).trans (le_add_of_nonneg_right (exp_pos _).le))
    (exp_pos _).le ((exp_pos _).le.trans (le_max_right _ _)))

/-- Assemble the ideal and finite-precision bounds with the same constants. -/
theorem from_comparison (hd : 2 ≤ d) (hc : 0 < c) (ha : ComparisonBound d c C) :
    let A := max C (exp (c * ↑(12 * D d)))
    RefinedBound d c A ∧ RoundedBound d c A := by
  intro A
  have hd1 : 1 ≤ d := by omega
  constructor
  · intro L w γ hL hw hg hg'
    rw [← retainedError_integral]
    have ht := retained_le_one L d w hg hg'
    rcases le_or_gt (12 * D d) L with hbig|hs
    · have hN := blocks_pos hd1 hbig
      exact (ha L w γ _ hL hbig hw hg hg' ht
        (sum_tv hd1 hN w hg hg')).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact ht.trans (small_grid hc hL hs hw γ)
  · intro L w δ γ hL hbig hw he _ hg hg'
    have hN := blocks_pos hd1 hbig
    rw [← sub_le_iff_le_add]
    refine (ha L w γ _ hL hbig hw hg hg'
      ((sub_le_self _ (half_pos he).le).trans (rounded_le_one L d w _ hg hg')) ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    exact fun g hb r hr => sub_le_iff_le_add.mpr (sum_rounded_tv hd1 hN w hg hg' g hb r hr he)

/-- The simultaneous estimates. No input hypothesis on unread blocks,
couplings, integrability, or a numerical error budget is required. -/
theorem bounds :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      RefinedBound d c C ∧ RoundedBound d c C := by
  obtain ⟨d₀,h₀,h⟩ := condCovOn_max
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  have hd2 : 2 ≤ d := by omega
  obtain ⟨c,C,hc,hC,ha⟩ := comparison (h d hd) hd2
  exact ⟨c,_,hc,hC.trans_le (le_max_left _ _),from_comparison hd2 hc ha⟩

/-- Eq. (11a), with the preceding inequality for depolarizing output.
Both TV distances are formed before taking the circuit expectation. -/
theorem refined :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (L w : ℕ) (γ : ℝ), 2 ≤ L → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
        filledError L d w γ ≤ retainedError L d w γ ∧
        retainedError L d w γ ≤ C * (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ))) := by
  obtain ⟨d₀,h₀,h⟩ := bounds
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨c,C,hc,hC,hb,_⟩ := h d hd
  refine ⟨c,C,hc,hC,?_⟩
  intro L w γ hL hw hg hg'
  exact ⟨filled_le_retained L d w hg hg',
    (retainedError_integral L d w γ).le.trans (hb L w γ hL hw hg hg')⟩

/-- Accuracy of the ideal sampler and its filled output. -/
theorem adaptive :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧ RefinedAccuracy d K := by
  obtain ⟨d₀,h₀,h⟩ := bounds
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨c,C,hc,hC,hb,_⟩ := h d hd
  exact refined_to_accuracy hc hC hb

/-- Same loss threshold for the encoded retained draws. -/
theorem ready :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧ Ready d K := by
  obtain ⟨d₀,h₀,h⟩ := bounds
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨c,C,hc,hC,_,hb⟩ := h d hd
  exact to_ready (by omega : 2 ≤ d) hc hC hb

/-- The encoded output law for any fixed homogeneous readout channel. -/
theorem channel :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (N : QubitChannel) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
      K * log (2/ε) ≤ ↑(L*L) * gammaEff N →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitHaar (Fin (circuitEdges L d).length)
      Integrable (Readout.error L d N w b) μ ∧ (∫ U, Readout.error L d N w b U ∂μ) ≤ ε := by
  obtain ⟨d₀,h₀,h⟩ := ready
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨K,hK,ha⟩ := h d hd
  exact ⟨K,hK,fun _ N _ hL he he' hr => encoded_channel (by omega) ha N hL he he' hr⟩

/-- Theorem 2, TV guarantee for the encoded depolarizing sampler. -/
theorem depolarizing :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1), K * log (2/ε) ≤ ↑(L*L) * γ →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitHaar (Fin (circuitEdges L d).length)
      let N := depolarizingChannel γ hg hg'
      Integrable (Readout.error L d N w b) μ ∧ (∫ U, Readout.error L d N w b U ∂μ) ≤ ε := by
  obtain ⟨d₀,h₀,h⟩ := ready
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨K,hK,ha⟩ := h d hd
  exact ⟨K,hK,fun _ _ _ hL he he' hg hg' hr =>
    encoded_depolarizing (by omega) ha hL he he' hg hg' hr⟩

end
end Paper.Seeded.TheoremTwo
