import Paper.Seeded.SpecialHaar
import Paper.Seeded.PhaseMean
import Paper.Seeded.BandReadout

/-!
# Readout error on the SU(4) ensemble

The circuit input is sampled from independent normalized Haar measures on
the determinant-one subgroup. Output basis changes need not have determinant
one. We therefore use Haar invariance on U(4) **before** rephasing and keep
the rephased gates in every finite-precision rule. We do not drop a phase
from a rounded entry or assert that rounding commutes with a basis change.
-/

set_option autoImplicit false
namespace Paper.Seeded.SpecialReadout

open Finset Real MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.HaarMeasure Paper.Seeded.Sampler Paper.Seeded.ChannelsConcrete Paper.Seeded.GatePrecision
open Paper.Seeded.FinitePrecision Paper.Seeded.IntegerQuery Paper.Seeded.AdaptiveWindow Paper.Seeded.Readout
open Paper.Seeded.SpecialHaar Paper.Seeded.PhaseCircuit

noncomputable section
variable {L d : ℕ} {ε : ℝ}

/-- At an arbitrary input, exact rotation followed by the encoded gate
sampler costs the retained-site error and two dyadic readout terms. -/
theorem pointwise (hd : 2 ≤ d) (N : QubitChannel) (hL : 2 ≤ L) (w : ℕ)
    (he : 0 < ε) (U : Gates L d) :
    let b := coinBits (L*L) (ε/2)
    error L d N w b U ≤ roundedTV L d w b (gammaEff N) (rotated N U) + ε/4 := by
  intro b
  obtain ⟨hl,hlh,hh⟩ := lam_bounds N
  obtain ⟨hg,hg',hq,hq',_⟩ := rate_bounds hl hlh hh
  refine (tv_triangle _ (dyadicChannel N w b U) _).trans
    (add_le_add ?_ ((readout_rounding N w b U).trans (BandReadout.readout_budget hL he)))
  let p := bornProb (applyAllSingles (fun _ => eigenUnitary N) (circuitState L d U))
  have ha : circuitBorn L d (rotated N U) = p := by
    unfold circuitBorn p
    rw [circuitState_absorb_singles hL hd (fun _ => eigenUnitary N) U]
    rw [FinitePrecision.rotated, dif_pos ⟨hL, hd⟩]
  have ht : noisyBorn N (circuitState L d U) = fill (gammaEff N) (fillBias N) (marginalDist p) := by
    funext x
    rw [noisyBorn_eq_mask_mixture, powerset_univ]
    apply sum_congr rfl
    intro S _
    dsimp only
    rw [push_marginalDist_fillKernel, mul_assoc]
  have hlaw : seedLaw (rotated N U) w (L * L + b) b =
      (fun T => (rule (rotated N U) (L * L + b) b).law T w) :=
    funext (seedLaw_eq _ _ _ _)
  refine le_trans (le_of_eq ?_) (filledTV_le w b hg hg' hq hq' (rotated N U))
  simp only [filledTV, ht, ha, dyadicChannel, hlaw]
  rfl

/-- Rephase the input, then absorb the output basis. The shift acts on the
entire U(4) product space. Only the shifted and rephased circuit is rounded. -/
theorem change_variables (V : Gates L d) (γ : ℝ) (w b : ℕ)
    {a : ℝ} (h : ∀ φ : Gates L d → Gates L d, Measurable φ → (∀ U, SamePhase U (φ U)) →
      (∫ U, roundedTV L d w b γ (φ U)
        ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ a) :
    let μ := circuitHaar (Fin (circuitEdges L d).length)
    let G := fun U : Gates L d =>
      roundedTV L d w b γ (fun j => V j * project (U j))
    Integrable G μ ∧ (∫ U, G U ∂μ) ≤ a := by
  intro μ G
  let shift : Gates L d ≃ᵐ Gates L d :=
    (Homeomorph.piCongrRight fun k => Homeomorph.mulLeft (V k)).toMeasurableEquiv
  have hmp : MeasurePreserving shift μ μ :=
    measurePreserving_pi (fun _ => haarU4) (fun _ => haarU4)
      (fun k => measurePreserving_mul_left haarU4 (V k))
  let P : Gates L d → Gates L d := fun U j => project (U j)
  let φ := shift ∘ P ∘ shift.symm
  have hm : Measurable φ :=
    shift.measurable.comp ((circuit_preserving _).measurable.comp shift.symm.measurable)
  have hp : ∀ U, SamePhase U (φ U) := by
    intro U
    have hs : SamePhase (shift (shift.symm U)) (shift (P (shift.symm U))) :=
      SamePhase.mul_left (fun j => project_phase (shift.symm U j)) V
    rw [shift.apply_symm_apply] at hs
    exact hs
  let F := fun U => roundedTV L d w b γ (φ U)
  have eq : G = F ∘ shift := by
    funext U
    simp only [G,F,φ,Function.comp_apply,shift.symm_apply_apply]
    rfl
  rw [eq]
  exact ⟨(hmp.integrable_comp_emb shift.measurableEmbedding).mpr
    (PhaseMean.rounded_integrable L d w b _ φ hm hp), (hmp.integral_comp' F).le.trans (h φ hm hp)⟩

/-- Integrability is transported by the gate projection together with the
inequality. This rules out relying on the default integral of an
unintegrable function. -/
theorem dominated (V : Gates L d) (γ : ℝ) (w b : ℕ) (F : Gates L d → ℝ)
    (hm : Measurable F) (hn : ∀ U, 0 ≤ F U)
    (hp : ∀ U, F U ≤ roundedTV L d w b γ (fun j => V j * U j) + ε/4)
    (h : ∀ φ : Gates L d → Gates L d, Measurable φ → (∀ U, SamePhase U (φ U)) →
      (∫ U, roundedTV L d w b γ (φ U)
        ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε/2 + ε/4) :
    let ν := circuitSU (Fin (circuitEdges L d).length)
    Integrable F ν ∧ (∫ U, F U ∂ν) ≤ ε := by
  intro ν
  let μ := circuitHaar (Fin (circuitEdges L d).length)
  let P : Gates L d → Gates L d := fun U j => project (U j)
  let G := fun U => roundedTV L d w b γ (fun j => V j * P U j)
  obtain ⟨hi,ht⟩ := change_variables V γ w b h
  have hG : Integrable G μ := hi
  have hG' : Integrable (fun U => G U + ε/4) μ := hG.add (integrable_const _)
  have hpt : ∀ U, F (P U) ≤ G U + ε/4 := fun U => hp (P U)
  have hF : Integrable (F ∘ P) μ := by
    refine hG'.mono' (hm.comp (circuit_preserving _).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    change ‖F (P U)‖ ≤ _
    rw [Real.norm_of_nonneg (hn (P U))]
    exact hpt U
  refine ⟨((circuit_preserving _).integrable_comp hm.aestronglyMeasurable).mp hF,
    (transfer F hm).le.trans ((integral_mono hF hG' hpt).trans ?_)⟩
  rw [integral_add hG (integrable_const (ε/4))]
  have hc : (∫ _ : Gates L d, ε/4 ∂μ) = ε/4 := by unfold μ; simp
  rw [hc]
  exact (add_le_add ht le_rfl).trans_eq (by ring)

/-- The fixed channel uses one eigenbasis for the entire lattice. -/
theorem output (hd : 2 ≤ d) (N : QubitChannel) (hL : 2 ≤ L) (w : ℕ)
    (he : 0 < ε)
    (h : ∀ φ : Gates L d → Gates L d, Measurable φ → (∀ U, SamePhase U (φ U)) →
      (∫ U, roundedTV L d w (coinBits (L*L) (ε/2)) (gammaEff N) (φ U)
        ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε/2 + ε/4) :
    let b := coinBits (L*L) (ε/2)
    let ν := circuitSU (Fin (circuitEdges L d).length)
    Integrable (error L d N w b) ν ∧ (∫ U, error L d N w b U ∂ν) ≤ ε := by
  intro b ν
  let V := absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
    (fun _ => eigenUnitary N)
  refine dominated V (gammaEff N) w b _ (measurable_error N w b)
    (fun _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)) ?_ h
  intro U
  have hp := pointwise hd N hL w he U
  rw [FinitePrecision.rotated, dif_pos ⟨hL,hd⟩] at hp
  exact hp

end
end Paper.Seeded.SpecialReadout
