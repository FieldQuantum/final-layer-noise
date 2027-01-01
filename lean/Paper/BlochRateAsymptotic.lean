import Paper.ArticleReadout
import Paper.EffectServiceResult
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Nonunital readout with subexponential inverse accuracy

For every fixed nonunital channel, log(1/ε) = o(n) suffices uniformly
over all choices of product bases, including choices varying with n.
The time guarantee is polynomial in n and 1/ε. It need not be polynomial
in n alone for all accuracy sequences covered here.
-/

set_option autoImplicit false
namespace Paper.BlochRate
open Filter Topology Asymptotics MeasureTheory Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.CycleCircuit
open Paper.CyclePrecision (Ensemble Sufficient)
open Paper.BasisTrace (rotated)
open Paper.DepthGeometry (Cyclic)
open Paper.EffectSampler (common Meets Effects Service)
open Paper.SpecialUnitary (productHaar)
noncomputable section

variable {ε : ℕ → ℝ} {C c r : ℝ} {d : ℕ}

/-- The threshold from the scale estimate tends to zero. -/
theorem threshold_limit (hC : 0 < C) (c : ℝ)
    (he : ∀ᶠ n in atTop, 0 < ε n)
    (hs : (fun n => log (1/ε n)) =o[atTop] (fun n : ℕ => (n:ℝ))) :
    Tendsto (fun n : ℕ => log (4*C/ε n) / c / (n:ℝ)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => log (4*C) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (hl.add hs.tendsto_div_nhds_zero).div_const c
  rw [zero_add,zero_div] at ht
  apply ht.congr'
  filter_upwards [he] with n hn
  rw [Real.log_div (show 4*C ≠ 0 by positivity) hn.ne',Real.log_div one_ne_zero hn.ne',log_one]
  ring

/-- The logarithmic condition in the main statement also holds eventually. -/
theorem main_limit (Z : ℝ) (he : ∀ᶠ n in atTop, 0 < ε n)
    (hs : (fun n => log (1/ε n)) =o[atTop] (fun n : ℕ => (n:ℝ))) :
    Tendsto (fun n : ℕ => Z * log ((n:ℝ)/ε n) / n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht := (hl.add hs.tendsto_div_nhds_zero).const_mul Z
  rw [zero_add,mul_zero] at ht
  apply ht.congr'
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hn hn'
  rw [Real.log_div (show (n:ℝ) ≠ 0 by positivity) hn.ne',Real.log_div one_ne_zero hn.ne',log_one]
  ring

theorem sufficient_subexponential (Z : ℝ) (hr : 0 < r)
    (he : ∀ᶠ n in atTop, 0 < ε n ∧ ε n ≤ 1)
    (hs : (fun n => log (1/ε n)) =o[atTop] (fun n : ℕ => (n:ℝ))) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, 2 ≤ L ∧ 0 < ε (L*L) ∧ ε (L*L) ≤ 1 ∧
      ∀ γ, r ≤ γ → Sufficient Z (L*L) γ (ε (L*L)) := by
  have h := (main_limit Z (he.mono fun _ hn => hn.1) hs).eventually_le_const hr
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (he.and h)
  refine ⟨max 2 n₀,fun L hL => ?_⟩
  obtain ⟨h₂,hn⟩ := max_le_iff.mp hL
  obtain ⟨⟨hp,hu⟩,hr'⟩ := h₀ (L*L) (hn.trans (Nat.le_mul_of_pos_right L (by omega)))
  exact ⟨h₂,hp,hu,fun _ hg => Or.inr (hr'.trans hg)⟩

/-- The threshold on L can be picked before the matching order and
measurement basis. The worst-case error ranges over all legal gate words,
with the numerical readout data fixed independently of the Haar circuit. -/
theorem nonunital_subexponential (hd : 550 ≤ d) (N : QubitChannel)
    (hn : applyChannel N 1 ≠ 1) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ ε : ℕ → ℝ,
      (∀ᶠ n in atTop, 0 < ε n ∧ ε n ≤ 1) →
      (fun n => log (1/ε n)) =o[atTop] (fun n : ℕ => (n:ℝ)) →
      ∃ L₀ : ℕ, ∀ {σ : ℕ → Fin 4}, Cyclic σ →
        EffectSampler.OracleGuarantee σ d K Z ∧
        ∀ L ≥ L₀, ∀ M : Site L → QubitChannel,
        (M = (fun _ => N) ∨ ∃ V : Site L → Gate Qubit, M = rotated (fun _ => N) V) →
        ∀ a : Effects L,
        let δ := ε (L*L)
        let m := ⌈1/δ⌉₊
        let μ := productHaar (Index σ L d)
        let W : Ensemble σ L d → ℝ := Service.worst M a K m
        (∀ A, Meets σ L d K A m M a δ) ∧ Integrable W μ ∧ (∫ S, W S ∂μ) ≤ δ := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Article.sampling hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro ε he hs
  have hp : 0 < Article.uniformRate N := (nonunital_all_bases N hn).1
  obtain ⟨L₀,h₀⟩ := sufficient_subexponential Z (lt_min hp (nonunital_gammaEff_pos N hn)) he hs
  refine ⟨L₀,fun {_} hσ => ⟨(H hσ).2.service,?_⟩⟩
  intro L hL M hM a δ m μ W
  obtain ⟨hl,hd',hu,hr⟩ := h₀ L hL
  have h₁ : 1 ≤ L := by omega
  letI : Nonempty (Site L) := ⟨(⟨0,h₁⟩,⟨0,h₁⟩)⟩
  have hc : min (Article.uniformRate N) (gammaEff N) ≤ common M := by
    rcases hM with rfl|⟨V,rfl⟩
    · rw [Article.homogeneous]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (Article.uniformRate_le N hn V)
  have hm : 1 ≤ δ*m := (CyclePrecision.inverse_parameter hd' hu).1
  have ha (A : ℕ) : Meets _ _ _ K A m M a δ := (H hσ).2.accurate h₁ hd' hu hm (hr _ hc) a
  exact ⟨ha,Service.worst_mean hd'.le ha⟩

end
end Paper.BlochRate
