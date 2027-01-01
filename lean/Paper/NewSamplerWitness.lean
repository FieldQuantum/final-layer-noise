import Paper.NewSamplerLaw
import Paper.NewBasicBudget
import Paper.CyclePrecisionWitness

/-!
# A nonempty direct-loop experiment at the constant loss threshold

An accuracy stream and a regular family of certified replies exist.
The instance is in the input access model of S1, which charges the
dyadic reply lengths and times. It entails no classical procedure for
obtaining arbitrary real digits without access to the input service.
-/

set_option autoImplicit false
namespace Paper.NewSampler
open Real Finset Filter Topology MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.CyclePrecision Paper.OracleInput
open Paper.DepthGeometry (Cyclic)
open Paper.NewBasic (Actual)
open Paper.NewLogScale (coefficient)
open Paper.SpecialUnitary (embed productHaar)
open Paper.AccuracyInput (Represents first_exists read representable)
variable {σ : ℕ → Fin 4} {L d K B q : ℕ} {γ ε Z : ℝ}

/-- A binary tolerance together with a legal measurable reply family.
The returned string, time charge, and rounded mask are those of the same run.
Here 16 and 1 are the parameters of the concrete dyadic reply witness. -/
def Realized (d K B q : ℕ) (σ : ℕ → Fin 4) (L : ℕ) (γ ε : ℝ) : Prop :=
  ∃ (he : 0 < ε) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (b : ℕ → Bool) (hb : Represents b ε) (o : Ensemble σ L d → Service σ L d),
    Service.Regular o ∧ (∀ X, (o X).Model (embed X) γ 16 1) ∧
    let R := read b (first_exists hb he)
    let M := R.1
    let n := L*L
    let μ := productHaar (Index σ L d)
    let run := fun X (s : Tape L M) => OperationalCost.run (o X) K M none s
    let F := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁)
      (state σ L d (embed X))) (LabelWords.empirical (fun s => (run X s).1))
    Fintype.card (Tape L M) = 2 ^ randomBits n M ∧
    (∀ s, Measurable (fun X => (run X s).1)) ∧
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ε ∧
    (∀ X s, (R.2 : ℝ) + ((run X s).2 : ℝ) ≤
      3 * (40 * (2 / ε + 1) ^ 2 + B * (↑n + 2 / ε + 1) ^ q)) ∧
    ∀ X, |(n : ℝ) * γ - ∑ S : Finset (Site L),
      LabelWords.empirical (sampledMask (o X) K M) S * (S.card : ℝ)| ≤ ε / 16

/-- Nonvacuity for either rate. This also handles one-site lattices. -/
theorem realize (h : Actual d K 16 1 B q σ L γ ε) (hL : 1 ≤ L)
    (he : 0 < ε) (he1 : ε ≤ 1) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) :
    Realized d K B q σ L γ ε := by
  obtain ⟨b,hb⟩ := representable he.le he1
  obtain ⟨o,ho,hs⟩ := Service.exists_regular σ L d h₀ h₁
  obtain ⟨hcard,hh⟩ := h he h₀ h₁ b hb
  obtain ⟨hi,hm,ht⟩ := hh o ho hs
  have hM := (AccuracyInput.budget hb he (first_exists hb he)).1
  exact ⟨he,h₀,h₁,b,hb,o,ho,hs,hcard,draw_measurable h₀ h₁ ho hs K _,hi,hm,ht,
    fun X => rounded_mean hL h₀ h₁ he hM (hs X) K⟩

/-- The same depth constants and polynomial work for all accuracy inputs.
At threshold, the exact mean mask size equals a constant independent of L.
The finite implementation differs from this mean by at most ε/16 at each
circuit, including when the threshold is attained at γ = 1. -/
theorem witness (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ) (B q : ℕ), 0 < K ∧ 0 < Z ∧ Rates d K 16 1 B q Z ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      let a := coefficient Z ε * log (1/ε)
      0 < a ∧ a = Z * log (2/ε) ∧
      Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ {L : ℕ}, a ≤ (↑(L*L):ℝ) →
      let γ := a / (↑(L*L):ℝ)
      (∑ S : Finset (Site L), maskWeight γ S * (S.card:ℝ)) = a ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Realized d K B q σ L γ ε := by
  obtain ⟨K,Z,hK,hZ,h⟩ := shared hd
  obtain ⟨B,q,hp⟩ := h 16 1
  refine ⟨K,Z,B,q,hK,hZ,hp,?_⟩
  intro ε he he' a
  obtain ⟨hc,hce,hf⟩ := hp.2.2.1 ε he he'
  have ha : 0 < a := mul_pos hc (log_pos ((lt_div_iff₀ he).mpr (by simpa using he')))
  refine ⟨ha,hce,tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
  intro L hn γ
  have hn' := ha.trans_le hn
  have hL : 1 ≤ L := by
    by_contra! hsmall
    simp [show L = 0 by omega] at hn'
  have h₀ : 0 ≤ γ := div_nonneg ha.le hn'.le
  have h₁ : γ ≤ 1 := (div_le_one hn').mpr hn
  constructor
  · rw [mask_mean,show Fintype.card (Site L) = L*L by simp [Site]]
    exact mul_div_cancel₀ a hn'.ne'
  · intro σ hσ
    exact realize (hf hσ L γ hL le_rfl) hL he he'.le h₀ h₁

end Paper.NewSampler
