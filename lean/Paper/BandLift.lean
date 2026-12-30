import Paper.MaskAverage
import Paper.SlidingCost
import Paper.SharpModel

/-! Physical band comparison for the retained row law.
The three estimates refer to the same circuit ensemble and the same mask.
No independence between individual prediction errors is used. -/

set_option autoImplicit false
namespace Paper.BandLift
open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.AdaptiveWindow Paper.BandConsequences
noncomputable section

def Comparison (d : ℕ) : Prop :=
  ∀ (L w : ℕ) (γ : ℝ), 1 ≤ N_of_Ld L d → 0 ≤ γ → γ ≤ 1 →
    retainedError L d w γ ≤ (∑ i, SlidingCost.cost L d w γ i) + ∑ i, BandChain.blockCost L d w γ i

def Sliding (d : ℕ) (A lam : ℝ) : Prop :=
  ∀ (L w : ℕ) (γ : ℝ), 4*w ≤ L → 12*side d ≤ L → 0 ≤ γ → γ ≤ 1 →
    sites L * exp (-lam/2*w) ≤ 1 →
    ∀ i, SlidingCost.cost L d w γ i ≤ A * (sites L * exp (-lam*w))

theorem physical_at {d : ℕ} {A B lam v : ℝ} (hd : 2 ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam) (hv : 0 ≤ v) (hv' : v < 1)
    (hc : Comparison d) (hs : Sliding d A lam) (hb : WholeCost.Deleted d B lam v) :
    ∃ P, Physical P d := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨P,hD,hA',hB',hl,hv'',hu⟩ := BandAssembly.parameters hd1 hA hB hlam hv hv'
  subst A B lam v
  refine ⟨P, ?_⟩
  intro L w γ _ hw hg hg' hbig hwin
  rw [hD] at hbig
  have hbig' : 12*side d ≤ L := by exact_mod_cast hbig
  exact BandAssembly.assemble hd1 hD hbig' _ _ _
    (hc L w γ (grid_nonempty hd1 hbig') hg hg')
    (hs L w γ hw hbig' hg hg' hwin)
    (fun i => MaskAverage.block_error_trials P hd hg hg' hu i hw hbig' hwin hb)

theorem sliding :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀,
      Sliding d (16 * exp 1 * (exp 1 + 1)) (1 / (4*(side d : ℝ))) := by
  obtain ⟨d₀, h16, H⟩ := SlidingCost.cost_le
  refine ⟨d₀, h16, ?_⟩
  intro d hd L w γ hw hbig hg hg' hwin
  have hD : 0 < (side d : ℝ) := by
    exact_mod_cast (show 0 < side d from side_pos (by omega))
  exact H d hd L w γ _ hw hbig hg hg'
    (one_div_le_one_div_of_le (by positivity) (by linarith)) hwin

end
end Paper.BandLift
