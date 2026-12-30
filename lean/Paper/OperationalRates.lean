import Paper.CyclePrecisionFixedThreshold
import Paper.ReviewDeletionProposition
import Paper.AccuracyScan

/-! # Nonvacuity of the asymptotic conditions and digital precision for S6 and S7 -/
set_option autoImplicit false
namespace Paper.OperationalRates
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.SpecialUnitary (embed productHaar)
open Paper.CyclePrecision (Ensemble)
open Paper.DepthGeometry (Cyclic)
open Paper.AccuracyInput (Represents read first_exists budget)
noncomputable section

/- Inverse-polynomial accuracy admits a genuinely partial mask, an admissible
physical rate and a sublinear width, for any fixed constant in the bound. -/
theorem feasible {Z a : ℝ} (hz : 0 < Z) (ha : 0 < a) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
    let n := L*L
    let ε := (n:ℝ)^(-a)
    let k := ⌈Z * log (n/(ε/2))⌉₊
    let γ := (k:ℝ)/n
    0 < ε ∧ ε ≤ 1 ∧ 1 ≤ k ∧ k ≤ L/4 ∧ k < n ∧
    0 < γ ∧ γ < 1 ∧ Z*log (2/ε) ≤ k ∧ Z*log (n/ε) / n ≤ γ ∧
    ((univ : Finset (Site L)).powersetCard k).Nonempty := by
  obtain ⟨L₀,H⟩ := Paper.InverseAccuracy.feasible_inverse_windows hz zero_lt_one ha
  refine ⟨L₀,?_⟩
  intro L hL n ε k γ
  obtain ⟨hl,he,he',hk,hw,_⟩ := H L hL
  have hn : 2 ≤ n := by unfold n; nlinarith
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hs : k < n := hw.trans_lt ((show L/4 < L by omega).trans_le
    (Nat.le_mul_of_pos_right L (by omega)))
  have bound : Z*log (n/ε) ≤ k :=
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (div_le_div_of_nonneg_left hp.le (by positivity) (by linarith))) hz.le).trans (Nat.le_ceil _)
  refine ⟨he,he',hk,hw,hs,div_pos (Nat.cast_pos.mpr hk) hp,
    (div_lt_one hp).mpr (by exact_mod_cast hs),?_,
    div_le_div_of_nonneg_right bound hp.le,?_⟩
  · exact (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (div_le_div_of_nonneg_right hn' he.le)) hz.le).trans bound
  · exact powersetCard_nonempty.mpr (by simpa [Site,n] using hs.le)

open Paper.CyclePrecision (Service)
theorem fixed_binary {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      ∀ T j : ℕ, ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L k : ℕ) (ε : ℝ), 1 ≤ L → k ≤ L*L → ∀ he : 0 < ε, ε ≤ 1 →
      Z * log (2/ε) ≤ k →
      ∀ o : Finset (Site L) → Ensemble σ L d → Service σ L d,
      (∀ S, S.card = k → Service.RegularEntries (o S)) →
      (∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) →
      ∀ (b : ℕ → Bool) (hb : Represents b ε),
      let r := read b (first_exists hb he)
      let n := L*L
      let μ := productHaar (Index σ L d)
      let F := fun S X => (o S X).fixedTV K k r.1 0 S X
      (∀ S, S.card = k → Integrable (F S) μ) ∧
      Paper.FixedCount.uniformMean k (fun S => ∫ X, F S X ∂μ) ≤ ε ∧
      (r.1:ℝ) ≤ 2/ε ∧ ∀ S : Finset (Site L), S.card = k →
        ∀ X s, r.2 + (o S X).timeFixed K k r.1 0 S s ≤ 40*(r.1+1)^2 + B*(n+r.1+1)^q := by
  obtain ⟨C,c,hC,hc,H⟩ := Paper.DepthProof.uniform_scale hd
  obtain ⟨K,hk,hK⟩ := Paper.OracleInput.width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := Paper.LossCount.absorb_factor hc hC
  refine ⟨K,Z,hk,hZ,?_⟩
  intro T j
  obtain ⟨B,q,ht⟩ := Service.polynomial_fixed d K T j 0
  refine ⟨B,q,?_⟩
  intro σ hσ L k ε hL hk he he' hr o ho hu b hb r n μ F
  obtain ⟨hm,hu',_,ht'⟩ := budget hb he (first_exists hb he)
  obtain ⟨hi,hf⟩ := Service.fixed_mean (H hσ) hK hL hk he hm (hz _ _ _ he he' hr) ho hu
  exact ⟨hi,hf,hu',fun S hs X s => Nat.add_le_add ht' (ht σ L k r.1 _ _ hk (hu S hs X) S s)⟩

open Paper.EffectSampler (common)
open Paper.BasisTrace (rotated)
open Paper.ArticleEvaluator
open Paper.CyclePrecision (Sufficient)

theorem product_binary {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      ∀ T j P k : ℕ, ∃ B q D e : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L : ℕ), 1 ≤ L → ∀ [Nonempty (Site L)],
      ∀ ε : ℝ, ∀ he : 0 < ε, ε ≤ 1 →
      ∀ (N : Site L → QubitChannel) (V : Site L → Gate Qubit),
      Sufficient Z (L*L) (common (rotated N V)) ε →
      ∀ (o : Ensemble σ L d → Paper.EffectSampler.Service σ L d)
        (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
      Paper.EffectSampler.Service.Regular o →
      (∀ S, (o S).Model (embed S) (rotated N V) T j) →
      ∀ (b : ℕ → Bool) (hb : Represents b ε),
      let r := Paper.AccuracyInput.read b (first_exists hb he)
      let m := r.1
      let n := L*L
      let μ := productHaar (Index σ L d)
      let ψ := fun S => state σ L d (embed S)
      let err := fun S => tv (Paper.BasisTrace.law N V (ψ S)) ((o S).distribution K m)
      (∀ S, (o S).effects m = (o 1).effects m) →
      r.2 ≤ 40*(m+1)^2 ∧ (m:ℝ) ≤ 2/ε ∧
      (∀ S s, (o S).time K m s ≤ B*(n+m+1)^q) ∧
      Integrable err μ ∧ (∫ S, err S ∂μ) ≤ ε ∧
      ((∀ x, |f x| ≤ 1) → Model g n P k f →
       Guarantee μ N V ψ (fun S => Paper.Article.drawService (o S) K m) f g n m
         (D*(n+m+1)^e) (3*ε)) := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Paper.Article.sampling hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro T j P k
  obtain ⟨B,q,ht⟩ := Paper.EffectSampler.Service.polynomial d K T j (by omega)
  obtain ⟨D,e,hD⟩ := Paper.ObservableCost.service_polynomial
    (A := fun n m => B*(n+m+1)^q) ⟨B,q,fun _ _ => le_rfl⟩ P k
  refine ⟨B,q,D,e,?_⟩
  intro σ hσ L hL _ ε he he' N V hr o f g ho hu b hb r m n μ ψ err ha
  obtain ⟨hm,hm',_,ht'⟩ := budget hb he (first_exists hb he)
  have htime := fun X => ht σ hσ L m hL _ _ (o X) (hu X)
  have htv : Integrable err μ ∧ (∫ S, err S ∂μ) ≤ ε := by
    simp only [err,ψ,Paper.BasisTrace.law_eq_hybrid]
    exact ((H hσ).2.service_expected hL he he' hm hr ho ha hu).2
  have hq (x : Site L → Bool) : Measurable (fun S => (o S).distribution K m x) := by
    simp only [fun S => (hu S).distribution_eq K m,ha]
    exact Paper.EffectSampler.law_measurable (ho.transcript _) _ K _ _ x
  refine ⟨ht',hm',htime,htv.1,htv.2,fun hf hg => Guarantee.mono ?_ (hD _ _) le_rfl⟩
  exact estimation _ _ _ _ _ _ (Paper.Article.law_measurable N V) hq hf he
    (Nat.mul_pos hL hL) ((div_le_iff₀ he).mpr (hm.trans_eq (mul_comm ε _)))
    hg htv.1 htv.2 htime

open Paper.CyclePrecision (ConfidenceGuarantee keptError_measurable)
open Paper.FixedCount (uniformMean)

theorem actual_success {σ : ℕ → Fin 4} {L d k K T j : ℕ} {D a b : ℝ}
    (h : ConfidenceGuarantee σ d K D a b)
    (hn : 1 ≤ L*L) (hk : k ≤ L*L) (hr : D*log ↑(L*L) ≤ k)
    (o : Finset (Site L) → Ensemble σ L d → Service σ L d)
    (ho : ∀ S, S.card = k → Service.RegularEntries (o S))
    (hu : ∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) :
    let n := L*L
    let μ := productHaar (Index σ L d)
    let good := fun S => {X | (o S X).fixedTV K k 1 ⌈a+b⌉₊ S X ≤ (n:ℝ)^(-a)}
    (∀ S, S.card = k → MeasurableSet (good S)) ∧
    1 - (n:ℝ)^(-b) ≤ uniformMean k (fun S => μ.real (good S)) := by
  intro n μ good
  let E := fun S X => (o S X).fixedTV K k 1 ⌈a+b⌉₊ S X
  have hmeas (S : Finset (Site L)) (hs : S.card = k) : Measurable (E S) := by
    simp only [E,fun X => (hu S hs X).fixedTV_transcript hk K 1 ⌈a+b⌉₊ S]
    exact keptError_measurable _ _ _ S ((ho S hs).measurable _)
  have hg (S : Finset (Site L)) (hs : S.card = k) : MeasurableSet (good S) :=
    measurableSet_le (hmeas S hs) measurable_const
  obtain ⟨_,_,H⟩ := h T j
  have ht := (H L k hn hk hr).2.2.2.2 o hu
  let bad := fun S => {X | (n:ℝ)^(-a) ≤ E S X}
  have hs (S : Finset (Site L)) (hc : S.card = k) :
      1 ≤ μ.real (good S) + μ.real (bad S) := by
    have he := measureReal_add_measureReal_compl (μ := μ) (hg S hc)
    rw [measureReal_univ_eq_one] at he
    refine he.symm.le.trans (add_le_add le_rfl (measureReal_mono ?_))
    intro X hx
    change ¬E S X ≤ (n:ℝ)^(-a) at hx
    exact (lt_of_not_ge hx).le
  have hc : Fintype.card (Site L) = n := by simp [Site,n]
  have hp : 0 < ((Fintype.card (Site L)).choose k:ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hc ▸ hk))
  refine ⟨hg,sub_le_iff_le_add.mpr (le_trans ?_ (add_le_add le_rfl ht))⟩
  change 1 ≤ uniformMean k (fun S => μ.real (good S)) +
    uniformMean k (fun S => μ.real (bad S))
  unfold uniformMean
  rw [← add_div,← sum_add_distrib,le_div_iff₀ hp,one_mul]
  refine le_trans ?_ (sum_le_sum fun S hS => hs S (mem_powersetCard.mp hS).2)
  simp [card_powersetCard]

end
end Paper.OperationalRates
