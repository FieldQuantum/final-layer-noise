import Paper.CyclePrecisionMachine
import Paper.CycleCircuitHaar

/-!
# Haar accuracy with adversarial choices of numerical replies

One integrable upper bound works simultaneously for all legal replies.
In particular the choices need not respect the gate phases. For measurable
reply functions the TV distance of the actual program is itself integrable
and has the same expectation bound.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.ReadoutSeeds
open Paper.Sampler Paper.CycleCircuit Paper.OracleInput Paper.ChannelsConcrete
open Paper.SpecialUnitary (SU4 embed productHaar measurable_embed)

noncomputable section
variable {σ : ℕ → Fin 4} {L d K M A : ℕ} {γ ε C c : ℝ}

abbrev Ensemble (σ : ℕ → Fin 4) (L d : ℕ) := Index σ L d → SU4

def majorant (σ : ℕ → Fin 4) (L d K M : ℕ) (γ : ℝ) (S : Ensemble σ L d) :=
  retainedTV σ L d (rows L K M) γ (embed S) + ↑(L*L) * (3 / (2:ℝ)^bits (L*L) M)

def actualError (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (A K M : ℕ) (S : Ensemble σ L d)
    (z : Raw σ L d) (a : Dyad) : ℝ :=
  tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed S)))
    (programLaw A K M z a)

theorem actualError_le (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (K : ℕ)
    {S : Ensemble σ L d} {z : Raw σ L d} {a : Dyad}
    (h : Supplied (embed S) γ A M z a) :
    actualError hγ hγ' A K M S z a ≤ majorant σ L d K M γ S :=
  programLaw_tv h K hγ hγ'

theorem majorant_mean (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hk : 0 < K) (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (hz : L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*γ) :
    Integrable (majorant σ L d K M γ) (productHaar (Index σ L d)) ∧
      (∫ S, majorant σ L d K M γ S ∂productHaar (Index σ L d)) ≤ ε := by
  have hi : retainedError σ L d (rows L K M) γ ≤ ε/2 := by
    rcases hz with rfl|hz
    · have hw : rows 1 K M = 1 := by
        have hh := Nat.mul_pos hk (scale_pos (1*1) M)
        rw [rows]
        split <;> omega
      rw [hw, retainedError_full]
      positivity
    · exact ideal_budget h hK hL hγ hγ' hε hM hz
  have hb := coin_budget (L*L) hε hM
  obtain ⟨hf,he⟩ := ideal_transfer σ L d (rows L K M) γ
  refine ⟨hf.add (integrable_const _), ?_⟩
  unfold majorant
  rw [integral_add hf (integrable_const _), he, integral_const]
  simp [-Nat.cast_mul]
  have ht : ↑(L*L) * (3 / (2:ℝ)^bits (L*L) M) ≤ ε/2 :=
    le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num)
      (by positivity)) (by positivity)) hb
  linarith only [hi, ht]

variable {z : Ensemble σ L d → Raw σ L d} {a : Ensemble σ L d → Dyad}

theorem target_measurable (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (x : Site L → Bool) : Measurable (fun S : Ensemble σ L d =>
      noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed S)) x) := by
    simp only [SquareFar.noisyBorn_depolarizing, SquareFar.depol_mask_mixture]
    refine Finset.measurable_sum _ fun B _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun y _ => Measurable.mul ?_ measurable_const
    exact Finset.measurable_sum _ fun u _ =>
      (born_continuous σ L d u).measurable.comp measurable_embed

theorem pair_measurable (hz : Measurable z) (ha : Measurable a)
    (F : Raw σ L d → Dyad → ℝ) : Measurable (fun S => F (z S) (a S)) :=
  (measurable_of_countable (fun y : Raw σ L d × Dyad => F y.1 y.2)).comp (hz.prodMk ha)

theorem program_measurable (A K M : ℕ) (hz : Measurable z) (ha : Measurable a)
    (x : Site L → Bool) : Measurable (fun S => programLaw A K M (z S) (a S) x) :=
  pair_measurable hz ha (fun u y => programLaw A K M u y x)

theorem actualError_nonneg (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (A K M : ℕ) (S : Ensemble σ L d)
    (z : Raw σ L d) (a : Dyad) :
    0 ≤ actualError hγ hγ' A K M S z a :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem actualError_measurable (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (A K M : ℕ) (hz : Measurable z) (ha : Measurable a) :
    Measurable (fun S => actualError hγ hγ' A K M S (z S) (a S)) := by
  unfold actualError tv
  refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
  have hp := target_measurable (σ := σ) (d := d) hγ hγ' x
  have hq := program_measurable A K M hz ha x
  exact continuous_abs.measurable.comp (hp.sub hq)


/-- Ordinary expectation for any measurable oracle. The circuit
ensemble is exact SU(4) Haar and no phase invariance of z is required. -/
theorem actualError_mean (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hk : 0 < K) (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (hr : L = 1 ∨ log (4*C/ε)/c ≤ ↑(L*L)*γ)
    (hz : Measurable z) (ha : Measurable a)
    (hs : ∀ S, Supplied (embed S) γ A M (z S) (a S)) :
    let F := fun S => actualError hγ hγ' A K M S (z S) (a S)
    Integrable F (productHaar (Index σ L d)) ∧
      (∫ S, F S ∂productHaar (Index σ L d)) ≤ ε := by
  intro F
  obtain ⟨hi,he⟩ := majorant_mean h hK hk hL hγ hγ' hε hM hr
  have hu : F ≤ majorant σ L d K M γ := fun S => actualError_le hγ hγ' K (hs S)
  have hf : Integrable F (productHaar (Index σ L d)) := by
    refine hi.mono' (actualError_measurable hγ hγ' A K M hz ha).aestronglyMeasurable
      (Filter.Eventually.of_forall fun S => ?_)
    have hp : 0 ≤ F S := actualError_nonneg hγ hγ' A K M S _ _
    rw [Real.norm_of_nonneg hp]
    exact hu S
  exact ⟨hf, (integral_mono hf hi hu).trans he⟩

end
end Paper.CyclePrecision
