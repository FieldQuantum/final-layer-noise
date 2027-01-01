import Paper.ReviewTensorlocalPhysical
import Paper.ReviewMaskavgCorner

/-!
# Methods, combining the estimates for the original square partition

The constants here use the radius shell sum for the row comparison and
the sharp success-probability coefficient in the corner estimate. Both
TV inequalities concern one depth, one grid and one Haar ensemble.
-/
set_option autoImplicit false
namespace Paper.Methods

open Finset Real MeasureTheory
open FinalLayer hiding side
open Paper.Circuit Paper.HaarMeasure Paper.Sampler Paper.MainTheorems
open Paper.AdaptiveWindow Paper.SpecialUnitary Paper.ChannelsConcrete
open Paper.BandGeometry Paper.BandClosure Paper.BandConsequences
open Paper.SharpModel Paper.RoundingBridge Paper.WholeCost
noncomputable section

/-- Simultaneous choices for the whole physical comparison. -/
theorem physical_parameters :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ P : Parameters,
      P.D = side d ∧ P.lam = WholeCost.rate d ∧
      P.ξ = exp (-min (P.lam/2) (1/3)) ∧ P.ξ < alpha P ∧ alpha P < 1 ∧
      Physical P d := by
  obtain ⟨d₁,hd₁,hrow⟩ := direct_sliding_mean
  obtain ⟨d₂,_,hpair⟩ := pair_estimate
  refine ⟨max d₁ d₂,hd₁.trans (le_max_left _ _),?_⟩
  intro d hd
  have hd₀ : 1 ≤ d := by omega
  obtain ⟨P,hD,hA,hB,hr,hv,hx,_,ha,ha',hu⟩ := choose_parameters hd₀
  have hb : Deleted d P.B P.lam P.v := by
    rw [hB,hr,hv]
    exact deleted_of_rate hd₀ (hpair d (by omega)) le_rfl
  refine ⟨P,hD,hr,hx,ha,ha',?_⟩
  intro L w γ _ hw hg hg' hbig hwin
  rw [hD] at hbig
  have hbig' : 12*side d ≤ L := by exact_mod_cast hbig
  refine BandAssembly.assemble hd₀ hD hbig' _ _ _
    (BandChain.decomposition hd₀ (grid_nonempty hd₀ hbig') w hg hg') ?_
    (fun i => MaskAverage.block_error_trials P (by omega) hg hg' hu i hw hbig' hwin hb)
  rw [hA,hr]
  exact hrow d (by omega) L w γ hw hbig' hg hg'

/-- A common positive rate can be fixed before the finite-size adjustment. -/
theorem sharp_scale {d : ℕ} {P : Parameters} (h : Physical P d) :
    ∃ C c : ℝ, Scale d C c ∧ c ≤ P.lam/2 ∧ c ≤ -log (alpha P) ∧
      c ≤ ReviewMaskavg.kappa P := by
  obtain ⟨c,hc,hwc,hac,hkc⟩ := ReviewMaskavg.rate_choice P
  let C := max 1 (max (coefficient P) (exp (c*(12*(P.D:ℝ)))))
  have hC : 1 ≤ C := le_max_left _ _
  have hus : max (coefficient P) (exp (c*(12*(P.D:ℝ)))) ≤ C := le_max_right _ _
  refine ⟨C,c,⟨hC,hc,?_⟩,hwc,hac,hkc⟩
  intro L w γ hL hw h₀ h₁
  have hw' : 4*w ≤ L := by omega
  have hn := sites_one hL
  have hn' := zero_le_one.trans hn
  have ht : sites L * exp (-c*w) ≤ tail c L w γ := le_add_of_nonneg_right (exp_pos _).le
  have ht' := (mul_nonneg hn' (exp_pos _).le).trans ht
  suffices hh : retainedError L d w γ ≤ C * tail c L w γ by
    simpa only [tail,sites,sq] using hh
  have htv := unit_bound L d w h₀ h₁
  rcases le_total 1 (sites L * exp (-P.lam/2*w)) with hs|hl
  · exact (BandAudit.short_window (Nat.cast_nonneg w) hn' hwc hs htv).trans
      (ht.trans (le_mul_of_one_le_left ht' hC))
  rcases le_total (12*P.D) L with hbig|hsmall
  · obtain ⟨I⟩ := h L w γ hL hw' h₀ h₁ (by exact_mod_cast hbig) hl
    exact (ReviewMaskavg.error_at_rate I h₀ h₁ hl hw' hbig hwc hac hkc).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hus) ht')
  · have hsmall' : (w:ℝ) ≤ 12*(P.D:ℝ) := by exact_mod_cast (show w ≤ 12*P.D by omega)
    have he : 1 ≤ exp (c*(12*(P.D:ℝ))) * exp (-c*w) := by
      rw [← exp_add,one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hsmall' hc.le]
    exact htv.trans (he.trans (mul_le_mul ((le_max_right _ _).trans hus)
      ((le_mul_of_one_le_left (exp_pos _).le hn).trans ht)
      (exp_pos _).le (zero_le_one.trans hC)))

/-- Both inequalities in the main Methods display, in their physical
bit convention, at every size including the one-site square. -/
theorem main_inequalities :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → ∀ (hg : 0 ≤ γ) (hg' : γ ≤ 1),
        let μ := productHaar (CircuitIndex L d)
        let f := fun A => tv (noisyBorn (depolarizingChannel γ hg hg')
          (circuitState L d (embed A))) (fair L d w γ (embed A))
        let g := fun A => retainedTV L d w γ (embed A)
        let n : ℝ := ↑(L*L)
        Integrable f μ ∧ Integrable g μ ∧ (∫ A, f A ∂μ) ≤ (∫ A, g A ∂μ) ∧
          (∫ A, g A ∂μ) ≤ C * (n * exp (-c*w) + exp (-c*(n*γ))) := by
  obtain ⟨d₀,hd₀,H⟩ := physical_parameters
  refine ⟨d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨P,_,_,_,_,_,hp⟩ := H d hd
  obtain ⟨C,c,hs,_⟩ := sharp_scale hp
  refine ⟨C,c,hs.large,hs.pos,?_⟩
  intro L w γ hL hw hg hg' μ f g n
  obtain ⟨hf,hf'⟩ := fair_tv L d w hg hg'
  obtain ⟨hi,he⟩ := ideal_transfer L d w γ
  exact ⟨hf,hi,hf'.trans_eq he.symm,he.le.trans (hs.short L w γ hL hw hg hg')⟩

end
end Paper.Methods
