import Paper.RouteRectanglesGrid
import Paper.GroupCostSharpBound
import Paper.GroupCostSharpSliding
import Paper.GroupAssemblyOutput

/-!
# The high-depth rectangle route through the two band comparisons

The cost of a reveal uses the full S3 rate β. The grouped parameters
have physical side 40dK and discount exp(-β/3). Neither the tiling nor
the depth estimate from S11 is used to obtain the rectangle bounds.
-/
set_option autoImplicit false
namespace Paper.RouteRectangles
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.GroupAssembly Paper.BandClosure
open Paper.SpecialUnitary (embed productHaar)
open Paper.ReviewWhole (beta)
open Paper.ReviewWhole.Variable (Width q)
open Paper.DepthGeometry (Cyclic)
open Paper.GroupCost (sharpDiscount sharpDiscount_pos sharpDiscount_lt_one)
noncomputable section

variable {σ : ℕ → Fin 4} {L d K : ℕ}

theorem band_parameters (H : Width d K) :
    ∃ P : Parameters, P.D = 40*d*K ∧
      P.v = exp (-|log (√(2*q d))|/36) ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → Physical σ P d := by
  let D := 40*d*K
  let b := beta (√(2*q d))
  have hβ : 1 ≤ b := (by norm_num : (1:ℝ) ≤ 2).trans (hole_rate H).2
  have hd : 4 ≤ d := le_trans (by decide) (Local.depth_large H.deep)
  have hD : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) H.positive
  obtain ⟨P,hside,hA,hB,hl,hv,hu⟩ := parameters hD
    (by positivity : 0 ≤ 144 * exp 1 * (exp 1 + 1)) (GroupCost.bound_nonneg D)
    (GroupCost.rate_pos hD) (sharpDiscount_pos b).le (sharpDiscount_lt_one (zero_lt_one.trans_le hβ))
  refine ⟨P,hside,?_,?_⟩
  · rw [hv,sharpDiscount]
    unfold b beta
    congr 1
    ring
  intro σ hσ L w γ _ hw hg hg' hbig hwin
  rw [hside] at hbig
  have hb : 12*D ≤ L := by exact_mod_cast hbig
  have hN : 1 ≤ ReviewSlide.count L d K := le_trans (by decide) (large_grid H hb)
  let G := partition H hN
  have hp := sharp_pair hσ H hN
  have hleaf : GroupCost.Deleted σ G d P.B P.lam P.v := by
    rw [hB,hv]
    exact hp.deleted_of_rate hβ hl.le
  refine assemble G hside hb _ _ _ (GroupChain.decomposition σ G d w hg hg') ?_
    (fun i => block_error_trials P hσ hd hg hg' hu i hw hb hwin hleaf)
  intro i
  rw [hA]
  exact hp.cost_le hβ hw hb hg hg' hl.le hwin i

theorem uniform_scale (H : Width d K) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ → Scale σ d C c := by
  obtain ⟨P,_,_,hp⟩ := band_parameters H
  obtain ⟨C,c,hC,hc,h⟩ := strong_S1 P
  refine ⟨C,c,hC,hc,?_⟩
  intro σ hσ
  refine ⟨hC,hc,?_⟩
  intro L w γ hL hw hγ hγ'
  have hw' : 4*w ≤ L := by omega
  simpa only [sites,sq] using h L w γ (retainedError σ L d w γ)
    ⟨hL,hw',hγ,hγ',unit_bound σ L d w hγ hγ',hp hσ L w γ hL hw' hγ hγ'⟩

open Paper.Sampler Paper.ChannelsConcrete

theorem retained (H : Width d K) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ {σ : ℕ → Fin 4}, Cyclic σ →
      ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → w ≤ L/4 → ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1),
        let μ := productHaar (Index σ L d)
        let f := fun S => retainedTV σ L d w γ (embed S)
        let g := fun S => tv (noisyBorn (depolarizingChannel γ hγ hγ')
          (state σ L d (embed S))) (fillLaw w γ (1/2) (born σ L d (embed S)))
        let n : ℝ := ↑(L*L)
        let B := C * (n * exp (-c*w) + exp (-c*(n*γ)))
        Integrable f μ ∧ (∫ S, f S ∂μ) ≤ B ∧ Integrable g μ ∧ (∫ S, g S ∂μ) ≤ B := by
  obtain ⟨C,c,hC,hc,h⟩ := uniform_scale H
  refine ⟨C,c,hC,hc,?_⟩
  intro σ hσ L w γ hL hw hg hg'
  obtain ⟨hi,hr⟩ := (h hσ).retained_ideal L w γ hL hw hg hg'
  exact ⟨hi,hr,(h hσ).depolarized hL hw hg hg'⟩

end
end Paper.RouteRectangles
