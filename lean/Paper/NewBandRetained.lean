import Paper.NewBandSweep

/-!
# Completing the pre-band proof of the basic retained bound

The finite sum over lost sets is taken after the SU(4) gate integral.
The two integrability lemmas include the singleton lattice so that the
Bochner integral is always the actual expectation.
-/
set_option autoImplicit false
namespace Paper.NewBand
open Finset Real FinalLayer MeasureTheory
open Paper.Circuit Paper.Sampler Paper.CycleCircuit Paper.SpecialUnitary
open Paper.RoutePrior (integral_F)
open Paper.DepthGeometry (Cyclic)
noncomputable section
variable {L d w : ℕ} {σ : ℕ → Fin 4} {γ : ℝ}

private theorem small_delta (hl : L < 2) (p : (Site L → Bool) → ℝ)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    deltaSite p T w i = 0 := by
  have he : windowOf w i = pastOf i := by
    refine filter_true_of_mem fun j _ => ?_
    have := i.1.isLt
    omega
  simp [deltaSite,retainedWindow,he]

theorem integrable_shift (hσ : Cyclic σ) (hd : 4 ≤ d) (W : Site L → Gate Qubit)
    (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    Integrable (fun U => deltaSite (measurement σ L d W U) T w i) (productHaar (Index σ L d)) := by
  by_cases hL : 2 ≤ L
  · by_cases hi : i ∈ T
    · have hBY : Disjoint (retainedWindow T w i) (oldOf w i) :=
        disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
      have he (U : Index σ L d → SU4) :=
        deltaSite_eq_residual_norm (p := measurement σ L d W U) (bornProb_nonneg _) T w hi
      simp_rw [he]
      exact (integral_F hσ hL hd W hBY i _).1
    · simp only [deltaSite, if_neg hi]
      exact integrable_zero _ _ _
  · simp only [small_delta (lt_of_not_ge hL)]
    exact integrable_zero _ _ _

theorem integrable_tv (hσ : Cyclic σ) (hd : 4 ≤ d) (W : Site L → Gate Qubit)
    (T : Finset (Site L)) (w : ℕ) :
    Integrable (fun U => tv (marginalDist (measurement σ L d W U) T)
      (rowSampler (measurement σ L d W U) T w)) (productHaar (Index σ L d)) := by
  by_cases hL : 2 ≤ L
  · unfold measurement
    simp only [state_absorb_singles hσ hL hd]
    exact (born_transfer (fun p => tv (marginalDist p T) (rowSampler p T w))
      (integrable_tv_retained T w) _).1
  · have he (U : Index σ L d → SU4) :
        tv (marginalDist (measurement σ L d W U) T) (rowSampler (measurement σ L d W U) T w) = 0 := by
      apply le_antisymm
      · simpa only [small_delta (lt_of_not_ge hL),sum_const_zero,zero_div] using
          rowSampler_tv_bound (bornProb_nonneg _) (normalized σ d W U) T w
      · exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    simp_rw [he]
    exact integrable_zero _ _ _

def retained (σ : ℕ → Fin 4) (d w : ℕ) (W : Site L → Gate Qubit) (γ : ℝ) :=
  ∑ S : Finset (Site L), maskWeight γ S *
    ∫ U, tv (marginalDist (measurement σ L d W U) (univ \ S))
      (rowSampler (measurement σ L d W U) (univ \ S) w) ∂productHaar (Index σ L d)

theorem hybrid (hσ : Cyclic σ) (hd : 4 ≤ d) (W : Site L → Gate Qubit)
    (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (w : ℕ) :
    retained σ d w W γ ≤ (∑ i, mean σ d w W γ i) / 2 := by
  unfold retained mean
  rw [sum_comm (s := (univ : Finset (Site L))),sum_div]
  refine sum_le_sum fun S _ => ?_
  rw [← mul_sum,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg h₀ _)
    (pow_nonneg (sub_nonneg.mpr h₁) _))
  let f := fun (i : Site L) U => deltaSite (measurement σ L d W U) (univ \ S) w i
  have hi (i : Site L) (_ : i ∈ univ) : Integrable (f i) (productHaar (Index σ L d)) :=
    integrable_shift hσ hd W _ _ i
  refine le_trans (b := ∫ U, (∑ i, f i U)/2 ∂productHaar (Index σ L d)) ?_ ?_
  · exact integral_mono (integrable_tv hσ hd W _ _) ((integrable_finset_sum _ hi).div_const _)
      fun U => rowSampler_tv_bound (bornProb_nonneg _) (normalized σ d W U) _ _
  · rw [integral_div,integral_finset_sum _ hi]
    exact le_rfl

/-- SM 1725–1728 by the forward sweep for the original S3 constants.
One pair of constants controls every target and the total variation. -/
theorem basic (hd : Local.threshold ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ {L w : ℕ} {σ : ℕ → Fin 4} {γ : ℝ}, Cyclic σ → w ≤ L/4 → 0 ≤ γ → γ ≤ 1 →
    ∀ W : Site L → Gate Qubit,
      let n := (↑(L*L):ℝ)
      let E := exp (-c*w) + exp (-c*(n*γ))
      (∀ i, mean σ d w W γ i ≤ C*n^2*E) ∧
      retained σ d w W γ ≤ (∑ i, mean σ d w W γ i) / 2 ∧
      (∑ i, mean σ d w W γ i) / 2 ≤ C*n^3*E := by
  obtain ⟨C,c,hC,hc,hs⟩ := sweep hd
  refine ⟨C,c,hC,hc,?_⟩
  intro L w σ γ hσ hw h₀ h₁ W n E
  have hd' : 4 ≤ d := by have := Local.depth_large hd; omega
  have hb := hs hσ hw h₀ h₁ W
  refine ⟨hb,hybrid hσ hd' W h₀ h₁ w,?_⟩
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => hb i)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [sum_const,card_univ,show Fintype.card (Site L) = L*L by simp [Site],nsmul_eq_mul]
  change n*(C*n^2*E)/2 ≤ _
  rw [show n*(C*n^2*E) = C*n^3*E by ring]
  exact div_le_self (by unfold E n; positivity) (by norm_num)

end
end Paper.NewBand
