import Paper.ReviewSlideAuxiliary
import Paper.BasisTraceTensor

/-!
# Independent basis projectors on an arbitrary finite qubit register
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

def bitGate (q : Qubit) : Gate Qubit := if q = 0 then 1 else pauliGate 1

theorem bit_column (q : Qubit) (G : Gate Qubit) (a : Qubit) :
    (G * bitGate q).val a 0 = G.val a q := by
  fin_cases q
  · simp [bitGate]
  change (G.val * pauli 1) a 0 = _
  simp [Matrix.mul_apply,Fin.sum_univ_two,pauli]

def column (W : V → Gate Qubit) (r : Config V) := productInput (W * (bitGate ∘ r))

theorem column_eq (W : V → Gate Qubit) (r x : Config V) :
    column W r x = rotation W x r := by
  rw [column,input_amplitude]
  simp only [Pi.mul_apply,Function.comp_apply,bit_column]
  rfl

def probability (ρ : Mat (Config V)) (W : V → Gate Qubit) (r : Config V) : ℝ :=
  ((star (rotation W) * ρ * rotation W) r r).re

theorem diagonal {ρ : Mat (Config V)} (h : ρ.PosSemidef) (W : V → Gate Qubit) (r : Config V) :
    0 ≤ (star (rotation W) * ρ * rotation W) r r := by
  have hp := (h.conjTranspose_mul_mul_same (rotation W)).2 (Pi.single r 1)
  simpa [dotProduct,mulVec,Pi.single_apply,Matrix.star_eq_conjTranspose] using hp

theorem nonnegative {ρ : Mat (Config V)} (h : ρ.PosSemidef) (W : V → Gate Qubit) (r : Config V) :
    0 ≤ probability ρ W r := (Complex.nonneg_iff.mp (diagonal h W r)).1

theorem normalized {ρ : Mat (Config V)} (h : ρ.trace = 1) (W : V → Gate Qubit) :
    ∑ r, probability ρ W r = 1 := by
  have hm : (star (rotation W) * ρ * rotation W).trace = 1 := by
    rw [trace_mul_cycle,(rotation_unitary W).2,one_mul,h]
  simpa only [Matrix.trace,diag_apply,Complex.re_sum,Complex.one_re] using congrArg Complex.re hm

theorem probability_trace {ρ : Mat (Config V)} (h : ρ.PosSemidef)
    (W : V → Gate Qubit) (r : Config V) :
    (probability ρ W r:ℂ) = (ρ * density (column W r)).trace := by
  have he : ((probability ρ W r):ℂ) = (star (rotation W) * ρ * rotation W) r r := by
    exact Complex.conj_eq_iff_re.mp ((h.conjTranspose_mul_mul_same (rotation W)).1.apply r r)
  rw [he]
  change _ = (ρ * pureDensity (column W r)).trace
  rw [trace_pureDensity]
  simp only [column_eq,Matrix.mul_apply,Matrix.star_apply,sum_mul]
  rw [sum_comm]

theorem average_tensor (u v : TwoStrings V) (r : Config V) :
    (∫ W, tensorEntry (density (column W r)) u v ∂inputHaar V) =
      (1/4 : ℂ)^Fintype.card V * ∑ H, (seed univ H : ℂ) * partialSwap H u v := by
  let A := bitGate ∘ r
  have hmp : MeasurePreserving (MeasurableEquiv.mulRight A) (inputHaar V) (inputHaar V) :=
    measurePreserving_pi (fun _ => haarU2) (fun _ => haarU2)
      (fun i => measurePreserving_mul_right haarU2 (A i))
  exact (hmp.integral_comp' (fun W => tensorEntry (density (productInput W)) u v)).trans
    (input_density u v)

theorem continuous_column (r x : Config V) :
    Continuous (fun W : V → Gate Qubit => column W r x) := by
  simp_rw [column_eq,rotation,tensor,Matrix.of_apply]
  exact continuous_finset_prod _ fun i _ =>
    (continuous_apply _).comp ((continuous_apply _).comp
      (continuous_subtype_val.comp (continuous_apply i)))

theorem integrable_tensor (u v : TwoStrings V) (r : Config V) :
    Integrable (fun W => tensorEntry (density (column W r)) u v) (inputHaar V) := by
  have hc (x y : Config V) : Continuous (fun W => density (column W r) x y) :=
    (continuous_column r x).mul (continuous_column r y).star
  exact ((hc u.1 v.1).mul (hc u.2 v.2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Basis

end
end Paper.ReviewSlide
