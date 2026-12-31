import Paper.Seeded.PhaseCircuit
import Paper.Seeded.BandSum

/-!
# Encoded gate estimates after a measurable choice of phases

The input to the rounded rule is the rephased circuit φ U. Its exact Born
law equals the one at U. This allows us to integrate each residual against
the original product Haar law, even when φ does not preserve that measure.
The rule itself is always evaluated at φ U.
-/

set_option autoImplicit false
namespace Paper.Seeded.PhaseMean

open Finset MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.HaarMeasure Paper.Seeded.Sampler Paper.Seeded.SingleSiteConcrete
open Paper.Seeded.FinitePrecision Paper.Seeded.GatePrecision Paper.Seeded.CoarseGrid
open Paper.Seeded.BandGeometry Paper.Seeded.BandChain Paper.Seeded.BandSum Paper.Seeded.PhaseCircuit

noncomputable section

variable {L d : ℕ} {γ : ℝ}

private theorem fixed_integrable (T : Finset (Site L)) (w m b : ℕ)
    (φ : Gates L d → Gates L d) (hm : Measurable φ) (hp : ∀ U, SamePhase U (φ U)) :
    Integrable (fun U => tv (marginalDist (circuitBorn L d (φ U)) T)
      ((rule (φ U) m b).law T w)) (circuitHaar (Fin (circuitEdges L d).length)) := by
  simp_rw [fun U => born_eq (hp U)]
  exact integrable_rule_tv T w (fun U => rule (φ U) m b)
    (fun z => (measurable_rule T w m b z).comp hm)

/-- Integrability holds for any bit budget, including on an empty coarse grid. -/
theorem rounded_integrable (L d w b : ℕ) (γ : ℝ)
    (φ : Gates L d → Gates L d) (hm : Measurable φ) (hp : ∀ U, SamePhase U (φ U)) :
    Integrable (fun U => roundedTV L d w b γ (φ U))
      (circuitHaar (Fin (circuitEdges L d).length)) :=
  integrable_finset_sum _ fun S _ =>
    (fixed_integrable (univ \ S) w (L * L + b) b φ hm hp).const_mul (maskWeight γ S)

theorem rounded_le_one (L d w b : ℕ) {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (φ : Gates L d → Gates L d) (hm : Measurable φ) (hp : ∀ U, SamePhase U (φ U)) :
    (∫ U, roundedTV L d w b γ (φ U) ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ 1 := by
  refine (integral_mono (rounded_integrable L d w b γ φ hm hp) (integrable_const (1 : ℝ))
    (fun U => rule_le_one L d w (φ U) (rule (φ U) (L * L + b) b) hg hg')).trans_eq ?_
  simp

/-- Fixed mask. Use local accuracy at φ U, then transfer only the two
exact residual tables back to the U(4) ensemble. -/
theorem fixed_bound (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) {ε : ℝ} (he : 0 < ε)
    (φ : Gates L d → Gates L d) (hm : Measurable φ) (hp : ∀ U, SamePhase U (φ U)) :
    let b := coinBits (L * L) ε
    (∫ U, tv (marginalDist (circuitBorn L d (φ U)) T) ((rule (φ U) (L * L + b) b).law T w)
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
    (∑ i ∈ T, (meanResidual L d (T ∩ blockPrefix d w i) (T ∩ earlier d w (bandRow d i)) i +
               meanResidual L d (retainedWindow T w i) ((T ∩ rowPrefix d w i) \ retainedWindow T w i) i)) / 2 +
      ε / 2 := by
  intro b
  have hL : 1 ≤ L := hN.trans (Nat.div_le_self _ _)
  have hn : 0 < L * L := Nat.mul_pos hL hL
  have hb (i : Site L) := integrable_residualNorm (d := d)
    (T ∩ blockPrefix d w i) (T ∩ earlier d w (bandRow d i)) i
  have hr (i : Site L) := integrable_residualNorm (d := d)
    (retainedWindow T w i) ((T ∩ rowPrefix d w i) \ retainedWindow T w i) i
  have hi := (integrable_finset_sum T fun i _ => (hb i).add (hr i)).div_const 2
  refine (integral_mono (fixed_integrable T w (L * L + b) b φ hm hp)
    (hi.add (integrable_const (ε / 2))) (fun U => ?_)).trans_eq ?_
  · have hq := rule_accuracy (φ U) (L * L + b) b
    rw [born_eq (hp U)] at hq ⊢
    have hnn := circuitBorn_nonneg L d U
    have ht := rounded_bound hnn (circuitBorn_sum L d U) hd hN hq T w
    simp_rw [blockGap_residual hnn hd hN, rowGap_residual hnn hd hN] at ht
    exact ht.trans (add_le_add le_rfl (dyadic_budget hn he))
  · rw [integral_add' hi (integrable_const (ε / 2)), integral_div,
      integral_finset_sum _ fun i _ => (hb i).add (hr i)]
    congr 1
    · congr 1
      exact sum_congr rfl fun i _ => integral_add (hb i) (hr i)
    · simp

/-- The two estimates averaged over the physical mask. The numerical cost
is paid once, with no error term for changing the gate phases. -/
theorem sum_tv (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (w : ℕ)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (g : Site L → ℝ) (hb : ∀ i, (∑ S, maskWeight γ S * blockMean L d w i S) ≤ g i)
    (r : ℝ) (hr : ∀ i S, rowMean L d w i S ≤ r) {ε : ℝ} (he : 0 < ε)
    (φ : Gates L d → Gates L d) (hm : Measurable φ) (hp : ∀ U, SamePhase U (φ U)) :
    (∫ U, roundedTV L d w (coinBits (L * L) ε) γ (φ U)
       ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
      (∑ i, (g i + r)) / 2 + ε / 2 := by
  let b := coinBits (L * L) ε
  unfold roundedTV
  rw [integral_finset_sum _ fun S _ =>
    (fixed_integrable (univ \ S) w (L * L + b) b φ hm hp).const_mul _]
  simp_rw [integral_const_mul]
  exact mask_sum w hg hg' g hb r hr _ (ε / 2)
    (fun S => fixed_bound hd hN (univ \ S) w he φ hm hp)

end
end Paper.Seeded.PhaseMean
