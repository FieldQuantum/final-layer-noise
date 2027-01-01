import Paper.Seeded.TheoremTwo
import Paper.Seeded.PhaseMean

/-!
# Theorem 2 for a measurable choice of gate phases

The constants are uniform over measurable maps on gate arrays that act by
unit complex scalars at each gate. The adaptive window and bit budget are
those of 'Paper.Seeded.BandReadout.Ready'. Its last ε/4 is left for rounding the
two readout parameters.
-/

set_option autoImplicit false
namespace Paper.Seeded.PhaseReady

open Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.HaarMeasure Paper.Seeded.FinitePrecision Paper.Seeded.AdaptiveWindow
open Paper.Seeded.BandAccuracy Paper.Seeded.BandGeometry Paper.Seeded.PhaseCircuit

noncomputable section

/-- One constant works for every lattice, tolerance, rate and choice of phases. -/
def Ready (d : ℕ) (K : ℝ) : Prop :=
  ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    K * log (2/ε) ≤ ↑(L*L) * γ →
    ∀ (φ : Gates L d → Gates L d), Measurable φ → (∀ U, SamePhase U (φ U)) →
    let w := window L (K * log (2 * ↑(L*L) / ε))
    let b := coinBits (L*L) (ε/2)
    (∫ U, roundedTV L d w b γ (φ U) ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
      ε/2 + ε/4

variable {L d w : ℕ} {c C ε γ : ℝ}

/-- The two exponential terms control all short windows. On grids below
the geometric cutoff a larger depth-dependent prefactor covers TV ≤ 1. -/
theorem short_bound (hd : 1 ≤ d) (hc : 0 < c) (ha : TheoremTwo.ComparisonBound d c C)
    (hL : 2 ≤ L) (hw : w ≤ L / 4) (he : 0 < ε) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (φ : Gates L d → Gates L d) (hm : Measurable φ) (hp : ∀ U, SamePhase U (φ U)) :
    (∫ U, roundedTV L d w (coinBits (L*L) ε) γ (φ U)
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
      max C (exp (c * ↑(12 * D d))) *
        (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ))) + ε/2 := by
  rw [← sub_le_iff_le_add]
  have ht := (sub_le_self _ (half_pos he).le).trans
    (PhaseMean.rounded_le_one L d w (coinBits (L*L) ε) hg hg' φ hm hp)
  rcases le_or_gt (12 * D d) L with hbig | hs
  · have hN := blocks_pos hd hbig
    refine (ha L w γ _ hL hbig hw hg hg' ht ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    exact fun g hb r hr => sub_le_iff_le_add.mpr
      (PhaseMean.sum_tv hd hN w hg hg' g hb r hr he φ hm hp)
  · exact ht.trans (TheoremTwo.small_grid hc hL hs hw γ)

/-- Full history pays only the numerical error for the retained draws. -/
theorem full_bound (hL : 2 ≤ L) (he : 0 < ε) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (φ : Gates L d → Gates L d) (hm : Measurable φ) (hp : ∀ U, SamePhase U (φ U)) :
    (∫ U, roundedTV L d L (coinBits (L*L) ε) γ (φ U)
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε/2 := by
  refine (integral_mono (PhaseMean.rounded_integrable L d L _ γ φ hm hp)
    (integrable_const (ε/2)) (fun U => ?_)).trans_eq ?_
  · have ht := roundedTV_le (show 0 < L*L by nlinarith) L he hg hg' (φ U)
    rwa [prediction_full, zero_add] at ht
  · simp

/-- Use the comparison estimates before specializing the phase map. -/
theorem ready :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧ Ready d K := by
  obtain ⟨d₀,h₀,h⟩ := BandColumns.condCovOn_max
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨c,C,hc,hC,ha⟩ := TheoremTwo.comparison (h d hd) (by omega)
  let A := max C (exp (c * ↑(12 * D d)))
  have hA : 0 < A := hC.trans_le (le_max_left _ _)
  refine ⟨scale c A, scale_pos hc A, ?_⟩
  intro L ε γ hL he he' hg hg' hμ φ hm hp w b
  unfold w window
  split
  · rename_i hw
    have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast (show 1 ≤ L*L by nlinarith)
    exact (short_bound (by omega) hc ha hL hw (half_pos he) hg hg' φ hm hp).trans
      (add_le_add (refined_budget hc hA hn he he' (Nat.le_ceil _) hμ) (by linarith))
  · exact (full_bound hL (half_pos he) hg hg' φ hm hp).trans (by linarith)

end
end Paper.Seeded.PhaseReady
