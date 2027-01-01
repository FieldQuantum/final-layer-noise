import Paper.CyclePrecisionFixedAccess

/-!
# Simultaneous oracle guarantees for the supplied-mask program

The masked supremum ranges over the gate replies separately for every
circuit and mask. Its expectation is taken before any rule for selecting
the replies is fixed. A measurable selection gives the usual mean
statement directly for the oracle program.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.OracleInput Paper.FixedCount Paper.LossCount
open Paper.SpecialUnitary (embed productHaar)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K M k A T j : ℕ} {ε C c : ℝ}

def keptContribution (K M : ℕ) (S : Finset (Site L)) (u : ℕ × Raw σ L d)
    (X : Ensemble σ L d) := by
  classical
  exact if Available (embed X) u.1 M u.2 then keptError u.1 K M S X u.2 else (0:ℝ)

def worstKept (σ : ℕ → Fin 4) (L d K M : ℕ) (S : Finset (Site L)) (X : Ensemble σ L d) :=
  ⨆ u, keptContribution K M S u X

theorem worstKept_measurable (σ : ℕ → Fin 4) (L d K M : ℕ) (S : Finset (Site L)) :
    Measurable (worstKept σ L d K M S) := by
  refine Measurable.iSup fun u => ?_
  have hs : MeasurableSet {X : Ensemble σ L d | Available (embed X) u.1 M u.2} := by
    simp only [Available.iff,Set.setOf_and]
    exact (entries_measurable _ _).inter (MeasurableSet.const _)
  classical
  exact Measurable.ite hs (keptError_measurable _ _ _ S measurable_const) measurable_const

theorem keptContribution_bounds (K M : ℕ) (S : Finset (Site L)) (u : ℕ × Raw σ L d)
    (X : Ensemble σ L d) :
    0 ≤ keptContribution K M S u X ∧
      keptContribution K M S u X ≤ keptBound σ L d K M S X := by
  unfold keptContribution
  split
  · exact ⟨div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num),
      keptError_le ‹_› K S⟩
  · exact ⟨le_rfl,keptBound_nonneg σ L d K M S X⟩

theorem keptContribution_le (K M : ℕ) (S : Finset (Site L)) (u : ℕ × Raw σ L d)
    (X : Ensemble σ L d) :
    keptContribution K M S u X ≤ worstKept σ L d K M S X := by
  apply le_ciSup _ u
  refine ⟨keptBound σ L d K M S X,?_⟩
  rintro _ ⟨v,rfl⟩
  exact (keptContribution_bounds K M S v X).2

theorem keptError_le_worst {X : Ensemble σ L d} {z : Raw σ L d}
    (h : Available (embed X) A M z) (K : ℕ) (S : Finset (Site L)) :
    keptError A K M S X z ≤ worstKept σ L d K M S X := by
  apply le_trans _ (keptContribution_le K M S (A,z) X)
  simp only [keptContribution,if_pos h,le_refl]

theorem worstKept_integrable (σ : ℕ → Fin 4) (L d K M : ℕ) (S : Finset (Site L)) :
    let μ := productHaar (Index σ L d)
    let F := worstKept σ L d K M S
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ∫ X, keptBound σ L d K M S X ∂μ := by
  intro μ F
  have hu : F ≤ keptBound σ L d K M S := fun X =>
    Real.iSup_le (fun u => (keptContribution_bounds K M S u X).2)
      (keptBound_nonneg σ L d K M S X)
  have hi := (keptBound_mean σ L d K M S).1
  have hf : Integrable F μ := by
    refine hi.mono' (worstKept_measurable σ L d K M S).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => ?_)
    have hp : 0 ≤ F X := (keptContribution_bounds K M S default X).1.trans
      (keptContribution_le K M S default X)
    rw [Real.norm_of_nonneg hp]
    exact hu X
  exact ⟨hf,integral_mono hf hi hu⟩

theorem worstKept_mean (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hL : 1 ≤ L) (hk : k ≤ L*L) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (hr : log (4*C / (ε / factor (L*L) k)) / c ≤ k) :
    let μ := productHaar (Index σ L d)
    let F := worstKept σ L d K (increased (L*L) k M)
    (∀ S, Integrable (F S) μ) ∧ uniformMean k (fun S => ∫ X, F S X ∂μ) ≤ ε := by
  intro μ F
  refine ⟨fun S => (worstKept_integrable σ L d K _ S).1, ?_⟩
  apply le_trans _ (fixedBound_mean h hK hL hk hε hM hr)
  unfold uniformMean
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun S _ => (worstKept_integrable σ L d K _ S).2) (by positivity)

namespace Service

theorem fixedRequest_zero (n k M : ℕ) :
    fixedRequest n k M 0 = increased n k M := by simp [fixedRequest]

theorem fixedRequest_one (n k J : ℕ) :
    fixedRequest n k 1 J = confidenceRequest n k J := by simp [fixedRequest,confidenceRequest]

theorem Entries.fixed_le_worst {X : Ensemble σ L d} {o : Service σ L d}
    (h : o.Entries (embed X) T j) (hk : k ≤ L*L)
    (K M : ℕ) (S : Finset (Site L)) :
    o.fixedTV K k M 0 S X ≤ worstKept σ L d K (increased (L*L) k M) S X := by
  rw [h.fixedTV_transcript hk]
  simp only [fixedRequest_zero]
  exact keptError_le_worst (h.available _) K S

theorem Entries.fixed_bad_confidence {X : Ensemble σ L d} {o : Service σ L d}
    (h : o.Entries (embed X) T j) (hk : k ≤ L*L)
    {J : ℕ} {S : Finset (Site L)} {t : ℝ} (ht : t ≤ o.fixedTV K k 1 J S X) :
    X ∈ failure σ L d K (confidenceRequest (L*L) k J) S t := by
  rw [← fixedRequest_one]
  exact h.fixed_bad hk ht

theorem fixed_mean (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hL : 1 ≤ L) (hk : k ≤ L*L) (hε : 0 < ε) (hM : 1 ≤ ε * M)
    (hr : log (4*C / (ε / factor (L*L) k)) / c ≤ k)
    {o : Finset (Site L) → Ensemble σ L d → Service σ L d}
    (ho : ∀ S, S.card = k → RegularEntries (o S))
    (hs : ∀ S, S.card = k → ∀ X, (o S X).Entries (embed X) T j) :
    let μ := productHaar (Index σ L d)
    let F := fun S X => (o S X).fixedTV K k M 0 S X
    (∀ S, S.card = k → Integrable (F S) μ) ∧
      uniformMean k (fun S => ∫ X, F S X ∂μ) ≤ ε := by
  intro μ F
  let m := increased (L*L) k M
  let A := allowance d T j (L*L) m
  let z := fun S X => (o S X).transcript m
  let G := fun S X => keptError A K m S X (z S X)
  have he (S : Finset (Site L)) (hS : S.card = k) : F S = G S := by
    funext X
    simp only [F,(hs S hS X).fixedTV_transcript hk,fixedRequest_zero]
    rfl
  have hm (S : Finset (Site L)) (hS : S.card = k) : Measurable (z S) := (ho S hS).measurable m
  have hu (S : Finset (Site L)) (hS : S.card = k) (X) : Available (embed X) A m (z S X) :=
    (hs S hS X).available m
  obtain ⟨hi,ha⟩ := fixedError_mean h hK hL hk hε hM hr hm hu
  refine ⟨fun S hS => (he S hS).symm ▸ hi S hS, ?_⟩
  apply le_trans _ ha
  unfold uniformMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro S hS
  rw [he S (mem_powersetCard.mp hS).2]

end Service
end
end Paper.CyclePrecision
