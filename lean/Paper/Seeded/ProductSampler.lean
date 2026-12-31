import Paper.Seeded.ProductEffects
import Paper.Seeded.ProductLaw
import Paper.Seeded.ProductRounding
import Paper.Seeded.SpecialReadout
import Paper.Seeded.PhaseReady

/-!
# Common-rate sampling on the SU(4) ensemble (arXiv SM, sm:obsprop)

M i may already include a different output basis at each site. The target
uses the tensor product of the actual local POVM effects. The finite law
uses a rounded common mask, encoded gates after exact basis absorption,
and conditional dyadic postprocessing of the sampled retained string.
-/

set_option autoImplicit false
namespace Paper.Seeded.ProductSampler

open Finset MeasureTheory Real FinalLayer
open Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.ChannelsConcrete Paper.Seeded.GatePrecision
open Paper.Seeded.FinitePrecision Paper.Seeded.AdaptiveWindow Paper.Seeded.SpecialHaar
open Paper.Seeded.ProductLaw Paper.Seeded.ProductEffects Paper.Seeded.ProductKernel

noncomputable section
variable {L d : ℕ} {g ε K : ℝ}

def minRate (M : Site L → QubitChannel) : ℝ :=
  if h : (univ : Finset (Site L)).Nonempty then
    univ.inf' h (fun i => gammaEff (M i)) else 0

theorem min_spec (M : Site L → QubitChannel) :
    0 ≤ minRate M ∧ minRate M ≤ 1 ∧ ∀ i, minRate M ≤ gammaEff (M i) := by
  have rg (i : Site L) : 0 ≤ gammaEff (M i) ∧ gammaEff (M i) ≤ 1 := by
    obtain ⟨hl,hlh,hh⟩ := lam_bounds (M i)
    have h := rate_bounds hl hlh hh
    exact ⟨h.1,h.2.1⟩
  unfold minRate
  split
  · rename_i hn
    obtain ⟨j,hj⟩ := hn
    have h (i : Site L) := Finset.inf'_le (f:=fun t => gammaEff (M t)) (mem_univ i)
    exact ⟨le_inf' _ _ (fun i _ => (rg i).1), (h j).trans (rg j).2, h⟩
  · exact ⟨le_rfl, zero_le_one, fun i => (rg i).1⟩

def factor (M : Site L → QubitChannel) (hL : 2 ≤ L) (hd : 2 ≤ d) : Gates L d :=
  absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd)
    (fun i => eigenUnitary (M i))

def shift (M : Site L → QubitChannel) (hL : 2 ≤ L) (hd : 2 ≤ d) (U : Gates L d) :
    Gates L d := fun j => factor M hL hd j * U j

theorem measurable_shift (M : Site L → QubitChannel) (hL : 2 ≤ L) (hd : 2 ≤ d) :
    Measurable (shift M hL hd) :=
  measurable_pi_lambda _ fun k => (measurable_pi_apply k).const_mul _

def target (M : Site L → QubitChannel) (U : Gates L d) :=
  hybridNoisyBorn M (circuitState L d U)

def sampler (M : Site L → QubitChannel) (hL : 2 ≤ L) (hd : 2 ≤ d)
    (g : ℝ) (w b : ℕ) (U : Gates L d) :=
  draws (down b g) (ProductRounding.rounded M g b) w b (shift M hL hd U)

theorem target_eq (M : Site L → QubitChannel) (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hle : ∀ i, g ≤ gammaEff (M i)) (U : Gates L d) :
    target M U = ideal g (kernel M g) (shift M hL hd U) := by
  funext x
  unfold target
  rw [hybrid_readout, circuitState_absorb_singles hL hd]
  exact expansion M hg hg' hle _ x

/-- Both families are measurable, normalized and nonnegative. -/
def Law (p : Gates L d → (Site L → Bool) → ℝ) : Prop :=
  (∀ U x, 0 ≤ p U x) ∧ (∀ U, ∑ x, p U x = 1) ∧ (∀ x, Measurable fun U => p U x)

theorem laws (M : Site L → QubitChannel) (hL : 2 ≤ L) (hd : 2 ≤ d)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hle : ∀ i, g ≤ gammaEff (M i)) (w b : ℕ) :
    Law (d:=d) (target M) ∧ Law (sampler M hL hd g w b) := by
  have hm := measurable_shift M hL hd
  have hi := ideal_prob (d:=d) hg hg' (stochastic M hg hg' hle)
  obtain ⟨ha,ha',_⟩ := down_bounds b hg
  have hj := draws_prob (d:=d) ha (ha'.trans hg')
    (ProductRounding.stochastic M hg hg' hle b) w b
  constructor
  · rw [show (target M : Gates L d → _) = fun U => ideal g (kernel M g) (shift M hL hd U)
      from funext (target_eq M hL hd hg hg' hle)]
    exact ⟨fun U => (hi _).1,fun U => (hi _).2,
      fun x => (measurable_ideal g (kernel M g) x).comp hm⟩
  · exact ⟨fun U => (hj _).1,fun U => (hj _).2,
      fun x => (measurable_draws _ _ w b x).comp hm⟩

/-- Any common replacement rate below all local rates is valid, including
one. No independence assumption is made on the measured quantum state. -/
theorem sampling_at (hd : 2 ≤ d) (ha : PhaseReady.Ready d K)
    (M : Site L → QubitChannel) (hL : 2 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hle : ∀ i, g ≤ gammaEff (M i))
    (hr : K * log (2/ε) ≤ ↑(L*L) * g) :
    let w := window L (K * log (2 * ↑(L*L) / ε))
    let b := coinBits (L*L) (ε/2)
    let μ := circuitSU (Fin (circuitEdges L d).length)
    let F := fun U => tv (target M U) (sampler M hL hd g w b U)
    Integrable F μ ∧ (∫ U, F U ∂μ) ≤ ε := by
  intro w b μ F
  obtain ⟨⟨_,_,hp⟩,⟨_,_,hq⟩⟩ := laws M hL hd hg hg' hle w b
  have hm : Measurable F :=
    (Finset.measurable_sum _ fun x _ =>
      continuous_abs.measurable.comp ((hp x).sub (hq x))).div measurable_const
  refine SpecialReadout.dominated (factor M hL hd) g w b F hm
    (fun _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)) ?_
    (ha L ε g hL he he' hg hg' hr)
  intro U
  unfold F
  rw [target_eq M hL hd hg hg' hle]
  exact (ProductLaw.bound hg hg' (stochastic M hg hg' hle) w b (shift M hL hd U)
    (ProductRounding.tv_le M hg hg' hle b)).trans
    (add_le_add le_rfl (BandReadout.readout_budget hL he))

/-- The product-basis conclusion for the minimum of the local rates. -/
theorem sampling :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L : ℕ) (hL : 2 ≤ L) (N : Site L → QubitChannel) (W : Site L → Gate Qubit)
        (ε : ℝ), 0 < ε → ε ≤ 1 →
      let M := fun i => postRotate (N i) (W i)
      let g := minRate M
      K * log (2/ε) ≤ ↑(L*L) * g →
      let w := window L (K * log (2 * ↑(L*L) / ε))
      let b := coinBits (L*L) (ε/2)
      let μ := circuitSU (Fin (circuitEdges L d).length)
      ∃ hd : 2 ≤ d,
      let F := fun U => tv (target M U) (sampler M hL hd g w b U)
      Integrable F μ ∧ (∫ U, F U ∂μ) ≤ ε := by
  obtain ⟨d₀,h₀,h⟩ := PhaseReady.ready
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨K,hK,ha⟩ := h d hd
  refine ⟨K,hK,?_⟩
  intro L hL N W ε he he' M g hr
  obtain ⟨hg,hg',hle⟩ := min_spec M
  exact ⟨by omega, sampling_at (by omega) ha M hL he he' hg hg' hle hr⟩

end
end Paper.Seeded.ProductSampler
