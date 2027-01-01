import Paper.LiteralScale
import Paper.RouteBudgetProduct
import Paper.RouteBudgetDepolarizing

/-!
# Literal budgets on the two sampling programs in S2 and S7

One pair of depth-dependent constants works for every phase and cyclic
permutation. The law in each TV is the count over the program's actual
random words. The reference noisy state uses the exact Haar gates.
-/
set_option autoImplicit false
namespace Paper.RouteBudget
noncomputable section
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.ChannelsConcrete
open Paper.DepthGeometry (Cyclic)
open Paper.CyclePrecision (Ensemble Sufficient)
open Paper.SpecialUnitary (embed productHaar)
open Paper.OracleInput (rows WidthConstant)
open Paper.EffectSampler (common Effects)
open Paper.BasisTrace (rotated)

variable {σ : ℕ → Fin 4} {L d m K T j : ℕ} {C c ε γ ν : ℝ}

/-- The computed mask and finite sweep, including their access to a
measurable gate service, have no basis cost. -/
theorem depolarizing_service (hL : 1 ≤ L) (he : 0 < ε) (hm : 1 ≤ ε*m)
    (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K) (hk : 0 < K)
    (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (hr : L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*γ)
    {o : Ensemble σ L d → CyclePrecision.Service σ L d}
    (ho : CyclePrecision.Service.Regular o)
    (hs : ∀ S, (o S).Model (embed S) γ T j) :
    let μ := productHaar (Index σ L d)
    let F := fun S => tv (noisyBorn (depolarizingChannel γ h0 h1)
      (state σ L d (embed S))) ((o S).distribution K m)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε/2 + ε/4 + ε/8 + ε/16 + 0 ∧
      ε/2 + ε/4 + ε/8 + ε/16 + 0 ≤ ε := by
  have hw : retainedError σ L d (rows L K m) γ ≤ ε/2 := by
    rcases hr with rfl|hr
    · have hfull : rows 1 K m = 1 := by
        have hh := Nat.mul_pos hk (OracleInput.scale_pos (1*1) m)
        rw [rows]
        split <;> omega
      rw [hfull,retainedError_full]
      positivity
    exact CyclePrecision.ideal_budget h hK hL h0 h1 he hm hr
  have ha : Measurable fun S => (o S).scalar m := ho.rates _
  have hm' := depolarizing_mean hL he hm h0 h1 hw (OracleInput.rows_le _ _ _)
    (ho.transcript m) ha (fun S => (hs S).supplied m)
  simp only [fun S => (hs S).distribution_eq h0 h1 K m]
  exact hm'.2.2.2

/-- Physical product-basis sampling. The channel and product basis may
vary over sites and are fixed independently of the circuit. -/
theorem product_service [Nonempty (Site L)] (hσ : Cyclic σ) (hL : 1 ≤ L) (hd : 4 ≤ d)
    (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (he : 0 < ε) (hm : 1 ≤ ε*m)
    (hν : ε/(32*↑(L*L)) < ν) (hν' : ν ≤ ε/(16*↑(L*L)))
    (N : Site L → QubitChannel) (V : Site L → Gate Qubit)
    (hr : L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*common (rotated N V))
    {a : Effects L} {o : Ensemble σ L d → EffectSampler.Service σ L d}
    (ho : EffectSampler.Service.Regular o) (ha : ∀ S, (o S).effects m = a)
    (hs : ∀ S, (o S).Model (embed S) (rotated N V) T j) :
    let μ := productHaar (Index σ L d)
    let F := fun S => tv (BasisTrace.law N V (state σ L d (embed S))) ((o S).distribution K m)
    Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ↑(L*L)*ν + ε/2 + ε/4 + ε/8 + ε/16 ∧
      ↑(L*L)*ν + ε/2 + ε/4 + ε/8 + ε/16 ≤ ε := by
  have hm' : 1 ≤ ε*(↑(512*m:ℕ) : ℝ) := by push_cast; linarith
  have hw := ArticleWindow.cutoff_le h hK hL he hm'
  have hu : rows L K (512*m) ≤ L/4 ∨ rows L K (512*m) = L := by
    unfold rows
    dsimp only
    split
    · exact Or.inl ‹_›
    · exact Or.inr rfl
  have hb := readout_service hσ hL hd h he hm hν hν' hr hw hu ho ha hs K
  simpa only [BasisTrace.law_eq_hybrid,EffectSampler.target,
    ReviewBlockorder.output_rows] using hb


/-- S2 and S7 with common constants for the polynomial-time programs
and the literal error allocation. The dyadic tolerance is chosen before
any gate or numerical effect reply. -/
theorem article (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    CyclePrecision.OracleGuarantee σ d K Z ∧ EffectSampler.OracleGuarantee σ d K Z ∧
    ∀ {L : ℕ} [Nonempty (Site L)] {ε : ℝ}, 1 ≤ L → 0 < ε → ε ≤ 1 →
    ∃ t : ℕ,
      let μ := productHaar (Index σ L d)
      let n : ℝ := ↑(L*L)
      let m := ⌈1/ε⌉₊
      let ν := 1/(2:ℝ)^t
      ε/(32*n) < ν ∧ ν ≤ ε/(16*n) ∧ n*ν ≤ ε/16 ∧
      (∀ γ : ℝ, ∀ (h0 : 0 ≤ γ) (h1 : γ ≤ 1), Sufficient Z (L*L) γ ε →
        ∀ {T j : ℕ} (o : Ensemble σ L d → CyclePrecision.Service σ L d),
        CyclePrecision.Service.Regular o → (∀ S, (o S).Model (embed S) γ T j) →
        let F := fun S => tv (noisyBorn (depolarizingChannel γ h0 h1)
          (state σ L d (embed S))) ((o S).distribution K m)
        Integrable F μ ∧ (∫ S, F S ∂μ) ≤ ε/2 + ε/4 + ε/8 + ε/16 + 0 ∧
          ε/2 + ε/4 + ε/8 + ε/16 + 0 ≤ ε) ∧
      (∀ (N : Site L → QubitChannel) (V : Site L → Gate Qubit),
        Z*log (2/ε) ≤ n*common (rotated N V) →
        ∀ {T j : ℕ} (o : Ensemble σ L d → EffectSampler.Service σ L d) (a : Effects L),
        EffectSampler.Service.Regular o → (∀ S, (o S).effects m = a) →
        (∀ S, (o S).Model (embed S) (rotated N V) T j) →
        let F := fun S => tv (BasisTrace.law N V (state σ L d (embed S)))
          ((o S).distribution K m)
        Integrable F μ ∧ (∫ S, F S ∂μ) ≤ n*ν + ε/2 + ε/4 + ε/8 + ε/16 ∧
          n*ν + ε/2 + ε/4 + ε/8 + ε/16 ≤ ε) := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  obtain ⟨K,hk,hK⟩ := OracleInput.width_constant hc C
  obtain ⟨Z,hZ,hz⟩ := SharpModel.log_constant (A := 2*C) (by linarith) hc
  rw [show 2*(2*C) = 4*C by ring] at hz
  refine ⟨K,Z,hk,hZ,?_⟩
  intro σ hσ
  have hd' : 4 ≤ d := by omega
  refine ⟨(CyclePrecision.simulation_with_constants (H hσ) hK hk hZ hz).service,
    (EffectSampler.with_constants hσ hd' (H hσ) hK hk hZ hz).service,?_⟩
  intro L _ ε hL he he'
  have hn : 1 ≤ L*L := Nat.mul_pos hL hL
  have hm := (CyclePrecision.inverse_parameter he he').1
  obtain ⟨t,ht,ht'⟩ := EffectPrecision.dyadic_threshold hn he he'
  refine ⟨t,ht,ht',(basis_scale hn he hm ht ht').2,?_,?_⟩
  · intro γ h0 h1 hr T j o ho hs
    have hg := (CyclePrecision.rate_of_sufficient hZ hL he hr).imp_right
      ((hz ε he he').trans ·)
    exact depolarizing_service hL he hm (H hσ) hK hk h0 h1 hg ho hs
  · intro N V hr T j o a ho ha hs
    exact product_service hσ hL hd' (H hσ) hK he hm ht ht' N V
      (Or.inr ((hz ε he he').trans hr)) ho ha hs

end
end Paper.RouteBudget
