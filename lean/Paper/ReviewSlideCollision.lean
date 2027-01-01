import Paper.ReviewSlideBasis

/-!
# Normalized random-basis collision probability and its swap trace
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

namespace Basis
open Matrix Paper.DepthProof.Moment Paper.AllToAll Paper.BasisTrace
open scoped ComplexOrder Kronecker
variable {V : Type} [DecidableEq V] [Fintype V]

def observation (V : Type) [DecidableEq V] [Fintype V] : Mat (TwoStrings V) :=
  ∑ H : Finset V, (seed univ H : ℂ) • partialSwap H

theorem observation_entry (u v : TwoStrings V) :
    observation V u v = ∑ H, (seed univ H:ℂ) * partialSwap H u v := by
  rw [observation,Matrix.sum_apply]
  exact sum_congr rfl (fun H _ => by rw [smul_apply,smul_eq_mul])

theorem projector_square {ρ : Mat (Config V)} (h : ρ.PosSemidef)
    (W : V → Gate Qubit) (r : Config V) :
    ((probability ρ W r^2:ℝ):ℂ) =
      ∑ u : TwoStrings V, ∑ v : TwoStrings V,
        (ρ ⊗ₖ ρ) u v * tensorEntry (density (column W r)) v u := by
  rw [Complex.ofReal_pow,probability_trace h,sq,← trace_kronecker,mul_kronecker_mul,Matrix.trace]
  exact sum_congr rfl fun _ _ => Matrix.mul_apply

theorem mean_square {ρ : Mat (Config V)} (h : ρ.PosSemidef) (r : Config V) :
    (∫ W, ((probability ρ W r^2:ℝ):ℂ) ∂inputHaar V) =
      (1/4:ℂ)^Fintype.card V * ((ρ ⊗ₖ ρ) * observation V).trace := by
  simp_rw [projector_square h]
  rw [integral_finset_sum _ (fun _ _ => integrable_finset_sum _ (fun _ _ =>
      (integrable_tensor _ _ r).const_mul _)),Matrix.trace,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_finset_sum _ (fun _ _ => (integrable_tensor _ _ r).const_mul _),
    Matrix.diag_apply,Matrix.mul_apply,mul_sum]
  exact sum_congr rfl fun v _ => by
    rw [integral_const_mul,average_tensor,observation_entry,mul_left_comm]

theorem normalized_collision {ρ : Mat (Config V)} (h : ρ.PosSemidef) :
    ((∫ W, (2:ℝ)^Fintype.card V * ∑ r, probability ρ W r^2 ∂inputHaar V : ℝ):ℂ) =
       ((ρ ⊗ₖ ρ) * observation V).trace := by
  have hi (r : Config V) :
      Integrable (fun W => ((probability ρ W r^2:ℝ):ℂ)) (inputHaar V) := by
    simp_rw [projector_square h]
    exact integrable_finset_sum _ fun _ _ => integrable_finset_sum _ fun _ _ =>
      (integrable_tensor _ _ r).const_mul _
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_sum]
  rw [integral_const_mul,integral_finset_sum _ (fun r _ => hi r)]
  simp_rw [mean_square h]
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [← mul_assoc,← mul_assoc,← mul_pow,← mul_pow]
  norm_num

theorem one_site {ρ : Mat (Config Unit)} (h : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ((∫ W, 2 * ∑ r, probability ρ W r^2 ∂inputHaar Unit : ℝ):ℂ) =
      2/3 * (1 + (ρ^2).trace) := by
  have he := normalized_collision h
  rw [Fintype.card_unit,pow_one] at he
  rw [he]
  have hs : (univ : Finset (Finset Unit)) = {∅, univ} := by decide
  have h₁ : partialSwap (∅ : Finset Unit) = 1 := by
    ext u v
    have h : exchangeSites ∅ u = u := by ext i <;> simp [exchangeSites,patched]
    simp [partialSwap,h,Matrix.one_apply,eq_comm]
  have h₂ : ((ρ ⊗ₖ ρ)*partialSwap univ).trace = (ρ^2).trace := by
    rw [trace_contraction,pow_two,Matrix.trace,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply,Matrix.mul_apply]
    refine sum_congr rfl fun y _ => ?_
    have hs : exchangeSites univ (x,y) = (y,x) := by ext i <;> simp [exchangeSites,patched]
    rw [hs,kroneckerMap_apply,mul_comm]
  rw [observation,hs,sum_insert (by decide),sum_singleton,seed_univ,seed_univ,h₁,
    Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,trace_smul,h₂,trace_kronecker,ht]
  norm_num
  ring

end Basis

end
end Paper.ReviewSlide
