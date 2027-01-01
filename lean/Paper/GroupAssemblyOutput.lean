import Paper.GroupAssembly

/-!
# Filled output laws for a cyclic schedule

The same contraction handles fair and biased replacements. For a general
qubit channel the output basis rotation is absorbed in the last gate at
each site and transported through the product SU(4) integral.
-/

set_option autoImplicit false
namespace Paper.GroupAssembly
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.ChannelsConcrete Paper.HaarMeasure
open Paper.SpecialUnitary (productHaar embed)
open Paper.CycleCircuit
open Paper.DepthGeometry (Cyclic)
noncomputable section

variable {σ : ℕ → Fin 4} {L d w : ℕ} {C c γ q : ℝ}

def fillTarget (γ q : ℝ) (p : (Site L → Bool) → ℝ) : (Site L → Bool) → ℝ :=
  push (maskWeight γ) (fun S => push (marginalDist p (univ \ S)) (fillKernel q S))

def fillLaw (w : ℕ) (γ q : ℝ) (p : (Site L → Bool) → ℝ) : (Site L → Bool) → ℝ :=
  push (maskWeight γ) (fun S => push (rowSampler p (univ \ S) w) (fillKernel q S))

def fillTV (w : ℕ) (γ q : ℝ) (p : (Site L → Bool) → ℝ) : ℝ :=
  tv (fillTarget γ q p) (fillLaw w γ q p)

theorem fillTV_le (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (U : Gates σ L d) :
    fillTV w γ q (born σ L d U) ≤ retainedTV σ L d w γ U := by
  have hm : ∀ S : Finset (Site L), 0 ≤ maskWeight γ S :=
    fun _ => mul_nonneg (pow_nonneg hγ _) (pow_nonneg (sub_nonneg.mpr hγ') _)
  exact tv_readout hm (fun S => marginalDist (born σ L d U) (univ \ S))
    (fun S => rowSampler (born σ L d U) (univ \ S) w) (fun S => fillKernel q S)
    (fun S => fillKernel_stochastic hq hq' S)

theorem fillTV_integrable (σ : ℕ → Fin 4) (L d w : ℕ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Integrable (fun U => fillTV w γ q (born σ L d U)) (circuitHaar (Index σ L d)) := by
  have hm : Measurable (fun U => fillTV w γ q (born σ L d U)) := by
    unfold fillTV tv
    refine (Finset.measurable_sum _ fun x _ => ?_).div measurable_const
    have hp : Measurable (fun U => fillTarget γ q (born σ L d U) x) :=
      Finset.measurable_sum _ fun S _ => measurable_const.mul (Finset.measurable_sum _ fun _ _ =>
        (Finset.measurable_sum _ fun y _ => (born_continuous σ L d y).measurable).mul
          measurable_const)
    have hs : Measurable (fun U => fillLaw w γ q (born σ L d U) x) :=
      Finset.measurable_sum _ fun S _ => measurable_const.mul (Finset.measurable_sum _ fun z _ =>
        (measurable_rowSampler (univ \ S) w z).mul measurable_const)
    exact continuous_abs.measurable.comp (hp.sub hs)
  refine Integrable.mono' (retainedTV_integrable σ L d w γ) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  have hnn : 0 ≤ fillTV w γ q (born σ L d U) :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  rw [Real.norm_of_nonneg hnn]
  exact fillTV_le hγ hγ' hq hq' U

theorem fillTV_average (σ : ℕ → Fin 4) (L d w : ℕ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (W : Gates σ L d) :
    let μ := productHaar (Index σ L d)
    let f := fun A => fillTV w γ q (born σ L d (W * embed A))
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ retainedError σ L d w γ := by
  have hi := fillTV_integrable σ L d w hγ hγ' hq hq'
  obtain ⟨ht,he⟩ := born_transfer (fillTV w γ q) hi W
  exact ⟨ht,he.le.trans ((integral_mono hi (retainedTV_integrable σ L d w γ)
    (fillTV_le hγ hγ' hq hq')).trans_eq (retainedError_integral σ L d w γ).symm)⟩

theorem fair_tv (σ : ℕ → Fin 4) (L d w : ℕ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    let μ := productHaar (Index σ L d)
    let f := fun A => tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed A)))
      (fillLaw w γ (1/2) (born σ L d (embed A)))
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ retainedError σ L d w γ := by
  have h := fillTV_average σ L d w hγ hγ' (q := 1/2) (by norm_num) (by norm_num) 1
  simpa only [one_mul, SquareFar.noisyBorn_depolarizing, SquareFar.depol_mask_mixture,
    born, fillTV, fillTarget] using h

theorem channel_target (N : QubitChannel) (ψ : State (Site L)) :
    noisyBorn N ψ = fillTarget (gammaEff N) (fillBias N)
      (bornProb (applyAllSingles (fun _ => eigenUnitary N) ψ)) := by
  funext x
  rw [noisyBorn_eq_mask_mixture, powerset_univ, fillTarget, push]
  refine sum_congr rfl fun S _ => ?_
  rw [push_marginalDist_fillKernel, mul_assoc]

def channelLaw (w : ℕ) (N : QubitChannel) (ψ : State (Site L)) : (Site L → Bool) → ℝ :=
  fillLaw w (gammaEff N) (fillBias N) (bornProb (applyAllSingles (fun _ => eigenUnitary N) ψ))

theorem channel_rates (N : QubitChannel) :
    0 ≤ gammaEff N ∧ gammaEff N ≤ 1 ∧ 0 ≤ fillBias N ∧ fillBias N ≤ 1 := by
  obtain ⟨hlo,hle,hhi⟩ := lam_bounds N
  obtain ⟨h,h',k,k',_⟩ := rate_bounds hlo hle hhi
  exact ⟨h,h',k,k'⟩

/-- Full history is available as soon as the window includes every earlier
row, including on the one-site lattice with zero preceding rows. -/
theorem fillLaw_full (hw : L ≤ w + 1) {p : (Site L → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (γ q : ℝ) :
    fillLaw w γ q p = fillTarget γ q p := by
  have hwin (s : Site L) : windowOf w s = pastOf s := by
    apply filter_true_of_mem
    intro j _
    have := s.1.2
    omega
  have hr (T : Finset (Site L)) : rowSampler p T w = marginalDist p T := by
    funext z
    have h := exact_prefix_prod hp hs T (L * L) le_rfl (pad T z)
    rw [prefixSites_full, inter_univ] at h
    simpa only [rowSampler, retainedWindow, hwin, marginalDist] using h
  simp only [fillLaw, fillTarget, hr]

theorem channelLaw_full (hw : L ≤ w + 1) (N : QubitChannel)
    {ψ : State (Site L)} (hψ : normSqState ψ = 1) : channelLaw w N ψ = noisyBorn N ψ := by
  have hfold (vs : List (Site L)) (φ : State (Site L)) :
      normSqState (vs.foldl (fun s v => applySingle v (eigenUnitary N) s) φ) = normSqState φ := by
    induction vs generalizing φ with
    | nil => rfl
    | cons v vs ih => exact (ih _).trans (applySingle_normSq v (eigenUnitary N) φ)
  rw [channel_target, channelLaw]
  exact fillLaw_full hw (bornProb_nonneg _) (bornProb_sum _
    ((hfold (univ : Finset (Site L)).toList ψ).trans hψ)) _ _

theorem exact_channel_tv_large (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (N : QubitChannel) (w : ℕ) :
    let μ := productHaar (Index σ L d)
    let f := fun A => tv (noisyBorn N (state σ L d (embed A)))
      (channelLaw w N (state σ L d (embed A)))
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ retainedError σ L d w (gammaEff N) := by
  let W := absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd)
    (fun _ => eigenUnitary N)
  obtain ⟨hg,hg',hq,hq'⟩ := channel_rates N
  have he (U : Gates σ L d) :
      applyAllSingles (fun _ => eigenUnitary N) (state σ L d U) = state σ L d (W * U) :=
    state_absorb_singles hσ hL hd _ U
  simpa only [channel_target, channelLaw, he, born, fillTV] using
    fillTV_average σ L d w hg hg' hq hq' W

theorem exact_channel_tv (hσ : Cyclic σ) (hd : 4 ≤ d) (L : ℕ) (N : QubitChannel) (w : ℕ) :
    let μ := productHaar (Index σ L d)
    let f := fun A => tv (noisyBorn N (state σ L d (embed A)))
      (channelLaw w N (state σ L d (embed A)))
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ retainedError σ L d w (gammaEff N) := by
  by_cases hL : 2 ≤ L
  · exact exact_channel_tv_large hσ hL hd N w
  intro μ f
  have he : f = fun _ => 0 := by
    funext A
    simp [f, channelLaw_full (by omega : L ≤ w+1) N (state_normalized σ L d (embed A)), tv]
  rw [he, integral_zero]
  obtain ⟨hg,hg',_⟩ := channel_rates N
  exact ⟨integrable_const _, sum_nonneg fun S _ =>
    mul_nonneg (mul_nonneg (pow_nonneg hg _) (pow_nonneg (sub_nonneg.mpr hg') _))
      (maskError_nonneg σ L d w S)⟩

theorem Scale.depolarized (h : Scale σ d C c) (hL : 1 ≤ L) (hw : w ≤ L/4)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) :
    let μ := productHaar (Index σ L d)
    let f := fun A => tv (noisyBorn (depolarizingChannel γ hγ hγ') (state σ L d (embed A)))
      (fillLaw w γ (1/2) (born σ L d (embed A)))
    let n : ℝ := ↑(L*L)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤ C * (n * exp (-c*w) + exp (-c*(n*γ))) := by
  obtain ⟨hi,he⟩ := fair_tv σ L d w hγ hγ'
  exact ⟨hi,he.trans (h.short L w γ hL hw hγ hγ')⟩

theorem Scale.channel (h : Scale σ d C c) (hσ : Cyclic σ) (hd : 4 ≤ d)
    (hL : 1 ≤ L) (hw : w ≤ L/4) (N : QubitChannel) :
    let μ := productHaar (Index σ L d)
    let f := fun A => tv (noisyBorn N (state σ L d (embed A)))
      (channelLaw w N (state σ L d (embed A)))
    let n : ℝ := ↑(L*L)
    Integrable f μ ∧ (∫ A, f A ∂μ) ≤
      C * (n * exp (-c*w) + exp (-c*(n*gammaEff N))) := by
  obtain ⟨hi,he⟩ := exact_channel_tv hσ hd L N w
  obtain ⟨hg,hg',_⟩ := channel_rates N
  exact ⟨hi,he.trans (h.short L w _ hL hw hg hg')⟩

end
end Paper.GroupAssembly
