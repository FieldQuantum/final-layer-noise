import Paper.ArticleServices

/-!
# Product-basis sampling and estimation with the same replies

A single error parameter and a single family of finite-precision
service replies give both conclusions of the S7 proposition. The
averaging program gets one independent random tape per draw.
-/
set_option autoImplicit false
namespace Paper.Article
open Finset MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete Paper.ArticleEvaluator Paper.CycleColumns
open Paper.CyclePrecision (Ensemble)
open Paper.EffectSampler (Service Effects common)
open Paper.BasisTrace (rotated)
open Paper.SpecialUnitary (embed productHaar)
open Paper.DepthGeometry (Cyclic)
noncomputable section

theorem observable_proposition {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j P k : ℕ, ∃ C q B b : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ L : ℕ, 1 ≤ L → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ [Nonempty (Site L)] (N : Site L → QubitChannel) (V : Site L → Gate Qubit),
    Z * Real.log (2/ε) ≤ ↑(L*L) * common (rotated N V) →
    ∀ (a : Effects L) (o : Ensemble σ L d → Service σ L d)
      (f : (Site L → Bool) → ℝ) (g : Evaluation (Site L → Bool)),
    let m := ⌈1/ε⌉₊
    Service.Regular o → (∀ S, (o S).effects m = a) →
    (∀ S, (o S).Model (embed S) (rotated N V) T j) →
    let μ := productHaar (Index σ L d)
    let ψ := fun S => state σ L d (embed S)
    let err := fun S => tv (BasisTrace.law N V (ψ S)) ((o S).distribution K m)
    (∀ S s, (o S).time K m s ≤ C*(L*L+m+1)^q) ∧
    Integrable err μ ∧ (∫ S, err S ∂μ) ≤ ε ∧
    ((∀ x, |f x| ≤ 1) → Model g (L*L) P k f →
     Guarantee μ N V ψ (fun S => drawService (o S) K m) f g (L*L) m
       (B*(L*L+m+1)^b) (3*ε)) := by
  obtain ⟨K,Z,hK,hZ,H⟩ := sampling hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro T j P k
  obtain ⟨C,q,hc⟩ := Service.polynomial d K T j (by omega)
  obtain ⟨B,b,hb⟩ := ObservableCost.service_polynomial
    (A := fun n m => C*(n+m+1)^q) ⟨C,q,fun _ _ => le_rfl⟩ P k
  refine ⟨C,q,B,b,?_⟩
  intro σ hσ L hL ε he he' _ N V hr a o f g m ho ha hs μ ψ err
  have hm := (CyclePrecision.inverse_parameter he he').1
  have htime := fun S => hc σ hσ L m hL _ _ (o S) (hs S)
  have hmeas (x : Site L → Bool) :
      Measurable (fun S => (o S).distribution K m x) := by
    simp only [fun S => (hs S).distribution_eq K m,ha]
    exact EffectSampler.law_measurable (ho.transcript _) _ K _ a x
  have htv : Integrable err μ ∧ (∫ S, err S ∂μ) ≤ ε := by
    simp only [err,ψ,BasisTrace.law_eq_hybrid]
    exact ((H hσ).2.service_expected hL he he' hm (Or.inl hr) ho ha hs).2
  refine ⟨htime,htv.1,htv.2,fun hf hg => Guarantee.mono ?_ (hb _ _) le_rfl⟩
  exact estimation _ _ _ _ _ _ (law_measurable N V) hmeas hf he (Nat.mul_pos hL hL)
    (Nat.le_ceil _) hg htv.1 htv.2 htime

open Paper.ObservableMean

theorem statistical_chain {X : Type*} [Fintype X] {q f : X → ℝ} {M : ℕ}
    (hn : ∀ x, 0 ≤ q x) (hq : ∑ x, q x = 1) (hf : ∀ x, |f x| ≤ 1)
    {ε : ℝ} (he : 0 < ε) (hM : 1/ε^2 ≤ (M:ℝ)) :
    let var := ∑ x, q x * (f x - mean q f)^2
    (∑ xs : Fin M → X, iid q xs * (empirical f xs - mean q f)^2) =
      ((M:ℝ)^2)⁻¹ * ∑ _i : Fin M, var ∧
    ((M:ℝ)^2)⁻¹ * (∑ _i : Fin M, var) = var/M ∧
    mae q q f M ≤ Real.sqrt (var/M) ∧ Real.sqrt (var/M) ≤ ε := by
  intro var
  obtain ⟨hm,hε⟩ := sample_count he hM
  have ha : ((M:ℝ)^2)⁻¹ * (∑ _i : Fin M, var) = var/M := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hp : (M:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨(empirical_variance hq f hm).trans ha.symm,ha,?_,?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [show var / M = _ from (empirical_variance hq f hm).symm]
    let z := fun xs : Fin M → X => Real.sqrt (iid q xs)
    let d := fun xs : Fin M → X => empirical f xs - mean q f
    have hz (xs) : z xs ^ 2 = iid q xs := Real.sq_sqrt (iid_nonneg hn xs)
    have hc := sum_mul_sq_le_sq_mul_sq univ z (fun xs => z xs * |d xs|)
    simp only [←mul_assoc,←sq,hz,mul_pow,sq_abs,iid_sum hq,one_mul] at hc
    exact hc
  · rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one] at hε
    exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (variance_le_one hn hq hf) (show 0 ≤ (M:ℝ) by positivity))).trans hε
end
end Paper.Article
