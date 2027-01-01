import Paper.ReviewOracleSampling

/-!
# Ordinary means at the literal S1 cutoff

The gate transcript may be selected measurably from the exact Haar
instance. Both laws count outputs on the finite fair tapes. The first
mean uses the exact independent mask, and the second uses the finite
mask routine.
-/
set_option autoImplicit false
namespace Paper.ArticleWindow
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.Sampler
open Paper.CyclePrecision Paper.OracleInput
open Paper.SpecialUnitary (embed productHaar measurable_embed)

variable {σ : ℕ → Fin 4} {L d K w M T j : ℕ} {C c γ ε : ℝ}
  {hγ : 0 ≤ γ} {hγ' : γ ≤ 1}

theorem Guarantee.service_mean (h : Guarantee σ L d K w M γ ε hγ hγ')
    {o : Ensemble σ L d → Service σ L d} (ho : Service.Regular o)
    (hs : ∀ X, (o X).Model (embed X) γ T j) :
    let A := allowance d T j (L*L) M
    let μ := productHaar (Index σ L d)
    let F := fun X => retainedErrorAt γ A M w (embed X) ((o X).transcript M)
    let G := fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ')
      (state σ L d (embed X))) (after A M w ((o X).transcript M) ((o X).scalar M))
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε ∧ Integrable G μ ∧ (∫ X, G X ∂μ) ≤ ε := by
  intro A μ F G
  have hz := ho.transcript M
  have ha : Measurable (fun X => (o X).scalar M) := ho.rates _
  have hf : Measurable F := by
    unfold F retainedErrorAt tv
    refine Finset.measurable_sum _ fun S _ => measurable_const.mul ?_
    refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
    have hp : Measurable (fun X : Ensemble σ L d =>
        marginalDist (born σ L d (embed X)) (univ \ S) x) :=
      Finset.measurable_sum _ fun u _ =>
        (born_continuous σ L d u).measurable.comp measurable_embed
    have hq := pair_measurable hz ha (fun u _ => before A M w u (univ \ S) x)
    exact continuous_abs.measurable.comp (hp.sub hq)
  have hg : Measurable G := by
    unfold G tv
    refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
    have hp := target_measurable (σ := σ) (d := d) hγ hγ' x
    have hq := pair_measurable hz ha (fun u y => after A M w u y x)
    exact continuous_abs.measurable.comp (hp.sub hq)
  have hf' : F ≤ bound σ L d w M γ := fun X =>
    ((h.2.2 X A _).1 ((hs X).entries.available M)).1
  have hg' : G ≤ bound σ L d w M γ := fun X =>
    ((h.2.2 X A _).2 _ ((hs X).supplied M)).1
  have fi : Integrable F μ := by
    refine h.1.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun X => ?_)
    have hp : 0 ≤ F X := sum_nonneg fun S _ => mul_nonneg
      (mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))
      (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
    rw [Real.norm_of_nonneg hp]
    exact hf' X
  have gi : Integrable G μ := by
    refine h.1.mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun X => ?_)
    have hp : 0 ≤ G X := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    rw [Real.norm_of_nonneg hp]
    exact hg' X
  exact ⟨fi, (integral_mono fi h.1 hf').trans h.2.1, gi, (integral_mono gi h.1 hg').trans h.2.1⟩

theorem literal_mean (hd : 550 ≤ d) :
    ∃ (C c : ℝ) (K : ℕ), 1 ≤ C ∧ 0 < c ∧ 0 < K ∧
      (∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ → GroupAssembly.Scale σ d C c) ∧
      ∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ →
      ∀ {L : ℕ} {γ ε : ℝ}, 1 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1), log (4*C/ε)/c ≤ ↑(L*L)*γ →
      ∀ {T j : ℕ} {o : Ensemble σ L d → Service σ L d}, Service.Regular o →
      (∀ X, (o X).Model (embed X) γ T j) →
      let M := ⌈1/ε⌉₊
      let w := cutoff L C c ε
      let A := allowance d T j (L*L) M
      let μ := productHaar (Index σ L d)
      let F := fun X => retainedErrorAt γ A M w (embed X) ((o X).transcript M)
      let G := fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ')
        (state σ L d (embed X))) (after A M w ((o X).transcript M) ((o X).scalar M))
      Guarantee σ L d K w M γ ε hγ hγ' ∧ Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε ∧
        Integrable G μ ∧ (∫ X, G X ∂μ) ≤ ε := by
  obtain ⟨C,c,K,hC,hc,hK,H,h⟩ := ReviewOracle.sampling hd
  refine ⟨C,c,K,hC,hc,hK,H,?_⟩
  intro σ hσ L γ ε hL he he' hγ hγ' hr T j o ho hs
  obtain ⟨_,_,hu⟩ := h T j
  have hh := (hu hσ hL he he' hγ hγ' hr).2.1
  exact ⟨hh,hh.service_mean ho hs⟩

end Paper.ArticleWindow
