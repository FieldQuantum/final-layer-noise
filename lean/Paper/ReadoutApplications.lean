import Paper.Heterogeneous
import Paper.ProductBasis
import Paper.ObservableMean

/-! Two applications with rotations chosen before drawing the circuit.
The first uses the complete finite-seed law. The second keeps the site-dependent
classical postprocessing exact and rounds the retained transitions. -/
set_option autoImplicit false
namespace Paper.ReadoutApplications
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.AdaptiveWindow
open Paper.FinitePrecision Paper.GatePrecision Paper.IntegerQuery Paper.Consequences
open Paper.SpecialUnitary Paper.Heterogeneous Paper.ObservableMean
noncomputable section

variable {L d : ℕ}

private theorem measurable_rotation (V : Site L → Gate Qubit) :
    Measurable (fun A : SpecialGates L d => ProductBasis.rotate V (embed A)) := by
  unfold ProductBasis.rotate
  by_cases h : 2 ≤ L ∧ 2 ≤ d
  · simp only [dif_pos h]
    exact (measurable_pi_lambda _ fun k => (measurable_pi_apply k).const_mul _).comp
      measurable_embed
  · simp only [dif_neg h]
    exact measurable_embed

theorem basis_mean :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (V : Site L → Gate Qubit) (γ ε : ℝ) (f h : (Site L → Bool) → ℝ),
        2 ≤ L → 0 ≤ γ → γ ≤ 1 → 0 < ε → ε ≤ 1 →
        (∀ x, |f x| ≤ 1) → (∀ x, |h x - f x| ≤ ε/2) →
        let z := K * log (↑(L*L) / (ε/2))
        let w := window L z
        let b := coinBits (L*L) (ε/2)
        let μ := productHaar (CircuitIndex L d)
        let err := fun A => roundedMAE
          (fill γ (1/2) (marginalDist (bornProb (applyAllSingles V (circuitState L d (embed A))))))
          (ProductBasis.law γ w b (ProductBasis.rotate V (embed A))) f h ⌈4/ε^2⌉₊
        z ≤ ↑(L*L) * γ → Integrable err μ ∧ (∫ A, err A ∂μ) ≤ 3*ε := by
  obtain ⟨d₀,h16,H⟩ := ProductBasis.channel_bound
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨K,hK,Hd⟩ := H d hd
  refine ⟨K,hK,?_⟩
  intro L V γ ε f h hL hγ hγ' hε hε' hf hh z w b μ err hz
  have hd' : 2 ≤ d := by omega
  have hb : 0 < b := (ProductBasis.fair_budget (Nat.mul_pos (by omega : 0 < L)
    (by omega : 0 < L)) hε hε').1
  let P := fun A : SpecialGates L d => fill γ (1/2)
    (marginalDist (bornProb (applyAllSingles V (circuitState L d (embed A)))))
  let Q := fun A : SpecialGates L d => ProductBasis.law γ w b (ProductBasis.rotate V (embed A))
  have hm := measurable_rotation (d := d) V
  have hp (x) : Measurable (fun A => P A x) := by
    have he (A : SpecialGates L d) : P A =
        fill γ (1/2) (marginalDist (circuitBorn L d (ProductBasis.rotate V (embed A)))) := by
      unfold P ProductBasis.rotate
      rw [dif_pos ⟨hL,hd'⟩, circuitState_absorb_singles hL hd' V (embed A)]
      rfl
    simp only [he, fill, push]
    exact Finset.measurable_sum _ fun S _ => measurable_const.mul
      (Finset.measurable_sum _ fun z _ =>
        (Finset.measurable_sum _ fun y _ =>
          (continuous_circuitBorn L d y).measurable.comp hm).mul measurable_const)
  have hq (x) : Measurable (fun A => Q A x) := by
    simp only [Q, ProductBasis.law_eq hγ hγ' hb, fill, push, seedLaw_eq]
    exact Finset.measurable_sum _ fun S _ => measurable_const.mul
      (Finset.measurable_sum _ fun z _ =>
        ((measurable_rule _ _ _ _ _).comp hm).mul measurable_const)
  have hsum (A) : ∑ x, Q A x = 1 := by
    unfold Q ProductBasis.law
    rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    rw [filter_true_of_mem (fun _ _ => mem_univ _), card_univ, ReadoutSeeds.seed_card]
    exact div_self (by positivity)
  obtain ⟨hi,ht⟩ := Hd L V γ ε hL hγ hγ' hε hε' hz
  exact rounded_estimation (P := P) (Q := Q) hp hq
    (fun _ _ => by unfold Q ProductBasis.law; positivity) hsum hf hε hh hi
    (ht.trans (by linarith))

/-- Site-dependent exact classical kernel, common erasure mask and finite words
for retained sites. Each channel is fixed independently of the gate draw. -/
theorem heterogeneous :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (M : Site L → QubitChannel) (g ε : ℝ),
        2 ≤ L → g ∈ Set.Icc (0 : ℝ) 1 → (∀ i, g ≤ gammaEff (M i)) → 0 < ε → ε ≤ 1 →
        let n := L*L
        let z := K * log (↑n / ε)
        let w := window L z
        let b := coinBits n ε
        let μ := productHaar (CircuitIndex L d)
        let err := fun A => tv (hybridNoisyBorn M (circuitState L d (embed A)))
          (maskedLaw g (fun i => gammaEff (M i)) (fun i => fillBias (M i))
            (seedLaw (ProductBasis.rotate (fun i => eigenUnitary (M i)) (embed A)) w (n+b) b))
        z ≤ ↑n * g → Integrable err μ ∧ (∫ A, err A ∂μ) ≤ ε := by
  obtain ⟨d₀,h16,H⟩ := finite_retained
  refine ⟨d₀,h16,fun d hd => ?_⟩
  obtain ⟨K,hK,Hd⟩ := H d hd
  refine ⟨K,hK,?_⟩
  intro L M g ε hL hg hle hε hε' n z w b μ err hz
  have hd' : 2 ≤ d := by omega
  let V := fun i => eigenUnitary (M i)
  let W := absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd') V
  let R := fun A : SpecialGates L d => ProductBasis.rotate V (embed A)
  have he (A : SpecialGates L d) : R A = W * embed A := dif_pos ⟨hL,hd'⟩
  let ret := fun A => ∑ S, maskWeight g S * maskTV L d w b S (R A)
  have hr : Integrable ret μ ∧ (∫ A, ret A ∂μ) ≤ ε := by
    simp only [ret, he]
    exact Hd L ε g (by nlinarith) hε hε' hg.1 hg.2 hz W
  have hstate (A : SpecialGates L d) :
      applyAllSingles V (circuitState L d (embed A)) = circuitState L d (R A) := by
    rw [he]
    exact circuitState_absorb_singles hL hd' V (embed A)
  have hbound (A) : err A ≤ ret A := by
    have hx := hybridNoisyBorn_tv M (circuitState L d (embed A)) hg hle (seedLaw (R A) w (n+b) b)
    rw [hstate] at hx
    exact hx
  have hm : Measurable err := by
    have hR := measurable_rotation (d := d) V
    unfold V at hstate
    simp only [err, hybridNoisyBorn_eq_product, hstate, tv]
    refine (Finset.measurable_sum _ fun y _ =>
      continuous_abs.measurable.comp (Measurable.sub ?_ ?_)).div measurable_const
    · exact Finset.measurable_sum _ fun x _ =>
        ((continuous_circuitBorn L d x).measurable.comp hR).mul measurable_const
    · simp only [maskedLaw, push, seedLaw_eq]
      exact Finset.measurable_sum _ fun S _ => measurable_const.mul
        (Finset.measurable_sum _ fun t _ =>
          ((measurable_rule _ _ _ _ _).comp hR).mul measurable_const)
  have hi : Integrable err μ := by
    refine Integrable.mono' hr.1 hm.aestronglyMeasurable (Filter.Eventually.of_forall fun A => ?_)
    have h0 : 0 ≤ err A := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hbound A
  exact ⟨hi,(integral_mono hi hr.1 hbound).trans hr.2⟩

end
end Paper.ReadoutApplications
