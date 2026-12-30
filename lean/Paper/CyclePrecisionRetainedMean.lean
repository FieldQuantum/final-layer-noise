import Paper.CyclePrecisionRetain

/-!
# Joint Haar and mask estimate for arbitrary gate replies

Even when the mask is given before the oracle replies, the same
integrable majorant works simultaneously for all those replies.
-/
set_option autoImplicit false
namespace Paper.CyclePrecision
open Finset Real MeasureTheory FinalLayer Paper.Circuit Paper.ReadoutSeeds Paper.Sampler
open Paper.CycleCircuit Paper.OracleInput Paper.TensorCost Paper.CycleColumns
open Paper.SpecialUnitary (SU4 embed productHaar measurable_embed)
noncomputable section
variable {σ : ℕ → Fin 4} {L d K M A : ℕ} {C c γ ε : ℝ}

def keptError (A K M : ℕ) (S : Finset (Site L)) (X : Ensemble σ L d) (z : Raw σ L d) :=
  tv (marginalDist (born σ L d (embed X)) (univ \ S)) (keptLaw A K M z (univ \ S))

def keptBound (σ : ℕ → Fin 4) (L d K M : ℕ) (S : Finset (Site L)) (X : Ensemble σ L d) :=
  let p := born σ L d (embed X)
  tv (marginalDist p (univ \ S)) (rowSampler p (univ \ S) (rows L K M)) +
    ↑(L*L) * (2 / (2:ℝ)^bits (L*L) M)

theorem keptError_le {X : Ensemble σ L d} {z : Raw σ L d}
    (h : Available (embed X) A M z) (K : ℕ) (S : Finset (Site L)) :
    keptError A K M S X z ≤ keptBound σ L d K M S X :=
  keptLaw_tv h K (univ \ S)

theorem keptBound_nonneg (σ : ℕ → Fin 4) (L d K M : ℕ) (S : Finset (Site L))
    (X : Ensemble σ L d) : 0 ≤ keptBound σ L d K M S X :=
  add_nonneg (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)) (by positivity)

theorem keptBound_mean (σ : ℕ → Fin 4) (L d K M : ℕ) (S : Finset (Site L)) :
    let μ := productHaar (Index σ L d)
    Integrable (keptBound σ L d K M S) μ ∧
      (∫ X, keptBound σ L d K M S X ∂μ) =
        maskError σ L d (rows L K M) S + ↑(L*L) * (2 / (2:ℝ)^bits (L*L) M) := by
  intro μ
  let f := fun p => tv (marginalDist p (univ \ S))
    (rowSampler p (univ \ S) (rows L K M))
  have ht := born_transfer (σ := σ) (d := d) f
    (integrable_tv_retained (univ \ S) (rows L K M)) 1
  simp only [one_mul] at ht
  refine ⟨ht.1.add (integrable_const _), ?_⟩
  change (∫ X, f (born σ L d (embed X)) + _ ∂μ) = _
  rw [integral_add ht.1 (integrable_const _),ht.2,integral_const]
  simp [μ,maskError,f]

theorem keptBound_average (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hε : 0 < ε) (hM : 1 ≤ ε * M) (hr : log (4*C/ε)/c ≤ ↑(L*L)*γ) :
    let μ := productHaar (Index σ L d)
    (∑ S, maskWeight γ S * ∫ X, keptBound σ L d K M S X ∂μ) ≤ ε := by
  have hsum : ∑ S : Finset (Site L), maskWeight γ S = 1 := by
    rw [← powerset_univ]
    exact mask_normalized γ
  have hi := ideal_budget h hK hL hγ hγ' hε hM hr
  have ht : ↑(L*L) * (2 / (2:ℝ)^bits (L*L) M) ≤ ε/2 :=
    le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num)
      (by positivity)) (by positivity)) (coin_budget (L*L) hε hM)
  dsimp only
  simp_rw [fun S => (keptBound_mean σ L d K M S).2, mul_add]
  rw [sum_add_distrib, ← sum_mul, hsum, one_mul]
  exact (add_le_add hi ht).trans (by linarith)

theorem keptError_measurable (A K M : ℕ) (S : Finset (Site L))
    {z : Ensemble σ L d → Raw σ L d} (hz : Measurable z) :
    Measurable (fun X => keptError A K M S X (z X)) := by
  unfold keptError tv
  refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
  have hp : Measurable (fun X : Ensemble σ L d =>
      marginalDist (born σ L d (embed X)) (univ \ S) x) :=
    Finset.measurable_sum _ fun u _ =>
      (born_continuous σ L d u).measurable.comp measurable_embed
  have hq : Measurable (fun X => keptLaw A K M (z X) (univ \ S) x) :=
    pair_measurable hz (measurable_const (a := (0 : Dyad)))
      (fun u _ => keptLaw A K M u (univ \ S) x)
  exact continuous_abs.measurable.comp (hp.sub hq)

theorem keptError_integrable (K : ℕ) (S : Finset (Site L))
    {z : Ensemble σ L d → Raw σ L d} (hz : Measurable z)
    (hs : ∀ X, Available (embed X) A M (z X)) :
    let μ := productHaar (Index σ L d)
    let F := fun X => keptError A K M S X (z X)
    Integrable F μ ∧ (∫ X, F X ∂μ) ≤ ∫ X, keptBound σ L d K M S X ∂μ := by
  intro μ F
  have hi := (keptBound_mean σ L d K M S).1
  have hu : F ≤ keptBound σ L d K M S := fun X => keptError_le (hs X) K S
  have hf : Integrable F μ := by
    refine hi.mono' (keptError_measurable A K M S hz).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => ?_)
    have hp : 0 ≤ F X := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    rw [Real.norm_of_nonneg hp]
    exact hu X
  exact ⟨hf, integral_mono hf hi hu⟩

theorem keptError_average (h : GroupAssembly.Scale σ d C c) (hK : WidthConstant C c K)
    (hL : 1 ≤ L) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hε : 0 < ε) (hM : 1 ≤ ε * M) (hr : log (4*C/ε)/c ≤ ↑(L*L)*γ)
    {z : Finset (Site L) → Ensemble σ L d → Raw σ L d}
    (hz : ∀ S, Measurable (z S)) (hs : ∀ S X, Available (embed X) A M (z S X)) :
    let μ := productHaar (Index σ L d)
    let F := fun S X => keptError A K M S X (z S X)
    let G := fun X => ∑ S, maskWeight γ S * F S X
    (∀ S, Integrable (F S) μ) ∧ Integrable G μ ∧ (∫ X, G X ∂μ) ≤ ε := by
  intro μ F G
  have hi (S) : Integrable (F S) μ :=
    (keptError_integrable K S (hz S) (hs S)).1
  refine ⟨hi, integrable_finset_sum _ fun S _ => (hi S).const_mul _, ?_⟩
  unfold G
  rw [integral_finset_sum _ fun S _ => (hi S).const_mul _]
  simp_rw [integral_const_mul]
  apply le_trans _ (keptBound_average h hK hL hγ hγ' hε hM hr)
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    (keptError_integrable K S (hz S) (hs S)).2
    (mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _))

end
end Paper.CyclePrecision
