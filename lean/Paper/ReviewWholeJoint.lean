import Paper.ReviewWholeHits
import Paper.ReviewWholePair

/-! # SM S3, the enlarged partition joint defect estimate -/
set_option autoImplicit false
namespace Paper.ReviewWhole.Variable
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.CircuitDisintegration
open Paper.CycleCircuit.Local (threshold depth_large)
open Paper.CycleCircuit.Exposed
open Paper.ReviewSlide (siteCell block block_in_grid siteCell_in_grid Box boxCost)
open scoped Classical
noncomputable section

variable {L d N K a b j s : ℕ} {v u : Point}

open ShellJoint (charge_mark neighbor_expansion charge_signed)

variable {M : Finset (Site L)}

theorem defect_cost (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M)
    (W : Labels) (hw : W ⊆ grid (ReviewSlide.count L d K)) :
    (∫ u, rootCost (circuitSignedWalsh L d M) i j (fun S => mark W (defects d K S)) u
      ∂circuitFlipMeasure L d M) ≤ 8 * (q d)^W.card := by
  have he := funext fun p : SupportPair ↥M => propext (defects_iff (d := d) (K := K) W (occupied p))
  rw [charge_mark,he]
  refine le_trans ?_ (absorb H W.card)
  exact neighbor_expansion (charge_signed (circuitSignedWalsh_flipLaw L d M) i j)
    (fun p => active d K (occupied p)) (by positivity)
    (fun Z hz _ hs => prescribed_cost H hN i j W Z hw hz hs)
    W ∅ (empty_subset _) (by simp) (fun _ hv hn => (hn hv).elim)

theorem joint (H : Width d K) (hN : 1 ≤ ReviewSlide.count L d K) (i j : ↥M) :
    Joint (circuitFlipMeasure L d M) (circuitSignedWalsh L d M) i j
      (grid (ReviewSlide.count L d K)) (defects d K) (q d) := by
  refine ⟨?_,cost_integrable (circuitSignedWalsh_flipLaw L d M).bounded i j,
    defect_cost H hN i j⟩
  intro S v hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
  exact block_in_grid (le_trans (by decide) (depth_large H.deep)) H.positive hN x.1

theorem local_moments (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ ReviewSlide.count L d K)
    (M : Finset (Site L)) (U : CycleCircuit.Gates CycleCircuit.standard L d) :
    LocalMoments (fun x : ↥M => block L d K x.1) (walsh (marginalDist L d M U)) := by
  intro A B hdisj
  rw [walsh_marginalDist,walsh_marginalDist,walsh_marginalDist,image_union]
  refine ReviewSlide.circuit_block_localMoments hd hK hN U (A.image Subtype.val) (B.image Subtype.val) ?_
  intro x hx y hy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  exact hdisj x hx' y hy'

end
end Paper.ReviewWhole.Variable
