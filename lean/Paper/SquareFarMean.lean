import Paper.SquareFarFlip
import Paper.CycleCircuitHaar

/-!
# S1. Exact first moment for the product SU(4) circuit ensemble

A separate output bit flip can be absorbed at the last gate touching that bit.
Transfer to the unitary group removes the phase restriction. This proves the joint
uniform marginal on every set of touched sites, even for incomplete schedules.
-/

set_option autoImplicit false

namespace Paper.SquareFar
open Finset MeasureTheory FinalLayer
open Paper.Circuit Paper.HaarMeasure Paper.SpecialUnitary Paper.CycleCircuit
noncomputable section

variable {L d : ℕ} {σ : ℕ → Fin 4}

def Touched (σ : ℕ → Fin 4) (d : ℕ) (i : Site L) : Prop :=
  (touchingIndices (edges σ L d) i).Nonempty

def meanBorn (σ : ℕ → Fin 4) (L d : ℕ) (x : Site L → Bool) : ℝ :=
  ∫ U, born σ L d (embed U) x ∂productHaar (Index σ L d)

theorem meanBorn_transfer (σ : ℕ → Fin 4) (L d : ℕ) (x : Site L → Bool)
    (A : CycleCircuit.Gates σ L d) :
    Integrable (fun U => born σ L d (A * embed U) x) (productHaar (Index σ L d)) ∧
    (∫ U, born σ L d (A * embed U) x ∂productHaar (Index σ L d)) =
      ∫ U, born σ L d U x ∂circuitHaar (Index σ L d) :=
  born_transfer (σ := σ) (L := L) (d := d) (fun p => p x)
    ((born_continuous σ L d x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) A

theorem meanBorn_integrable (σ : ℕ → Fin 4) (L d : ℕ) (x : Site L → Bool) :
    Integrable (fun U => born σ L d (embed U) x) (productHaar (Index σ L d)) := by
  simpa only [one_mul] using (meanBorn_transfer σ L d x 1).1

theorem meanBorn_sum (σ : ℕ → Fin 4) (L d : ℕ) : ∑ x, meanBorn σ L d x = 1 := by
  unfold meanBorn
  rw [← integral_finset_sum _ (fun x _ => meanBorn_integrable σ L d x)]
  simp [born_sum]

theorem meanBorn_flip {i : Site L} (h : Touched σ d i) (x : Site L → Bool) :
    meanBorn σ L d (invertBit x i) = meanBorn σ L d x := by
  obtain ⟨A,hA⟩ := absorb_touched (edges σ L d) (fun _ he => (edges_proper he).1) h ChannelsConcrete.pauliXGate
  have he (U : Index σ L d → SU4) :
      born σ L d (A * embed U) x = born σ L d (embed U) (invertBit x i) := by
    unfold born state
    rw [← hA, born_flip]
  have ht := (meanBorn_transfer σ L d x A).2.trans (meanBorn_transfer σ L d x 1).2.symm
  simpa only [one_mul, he, meanBorn] using ht

theorem meanBorn_marginal {T : Finset (Site L)} (ht : ∀ i ∈ T, Touched σ d i) :
    Paper.Sampler.marginalDist (meanBorn σ L d) T = uniform ↥T := by
  apply uniform_of_walsh (marginal_sum (meanBorn_sum σ L d) T)
  intro S hs
  obtain ⟨i,hi⟩ := hs
  rw [walsh_marginal]
  exact flip_walsh_zero (meanBorn_flip (ht _ i.property)) (mem_image_of_mem Subtype.val hi)

theorem meanBorn_uniform (ht : ∀ i : Site L, Touched σ d i) :
    meanBorn σ L d = uniform (Site L) := by
  apply uniform_of_walsh (meanBorn_sum σ L d)
  rintro S ⟨i, hi⟩
  exact flip_walsh_zero (meanBorn_flip (ht i)) hi

theorem meanBorn_marginal_integral {T : Finset (Site L)} (ht : ∀ i ∈ T, Touched σ d i)
    (x : ↥T → Bool) :
    (∫ U, Paper.Sampler.marginalDist (born σ L d (embed U)) T x ∂productHaar (Index σ L d)) =
      (1 / 2 : ℝ) ^ T.card := by
  have h := congrFun (meanBorn_marginal ht) x
  unfold Paper.Sampler.marginalDist Paper.Sampler.marginalOn at h ⊢
  rw [integral_finset_sum _ (fun y _ => meanBorn_integrable σ L d y)]
  simpa only [meanBorn, uniform, Fintype.card_coe] using h

theorem meanBorn_uniform_schedule (hσ : DepthGeometry.Cyclic σ)
    (hL : 2 ≤ L) (hd : 4 ≤ d) (x : Site L → Bool) :
    (∫ U, born σ L d (embed U) x ∂productHaar (Index σ L d)) = (1/2 : ℝ) ^ (L^2) := by
  have h := meanBorn_uniform (σ := σ) (d := d) (edges_touching_nonempty hσ hL hd)
  simpa only [meanBorn, uniform, Site, Fintype.card_prod, Fintype.card_fin, sq] using congrFun h x

theorem meanBorn_uniform_circuit (hL : 2 ≤ L) (hd : 2 ≤ d) (x : Site L → Bool) :
    (∫ U, circuitBorn L d (embed U) x ∂productHaar (Fin (circuitEdges L d).length)) =
      (1/2 : ℝ) ^ (L^2) := by
  have h := meanBorn_uniform (σ := standard) (d := d) (circuitEdges_touching_nonempty hL hd)
  simpa only [meanBorn, uniform, Site, Fintype.card_prod, Fintype.card_fin, sq] using congrFun h x

end
end Paper.SquareFar
