import Paper.ReviewSlideCollision

/-!
# The random-basis identity for an arbitrary marginal, including entangled inputs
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
open Matrix Paper.DepthProof.Moment Paper.AllToAll Paper.ShellCut
open scoped ComplexOrder Kronecker
variable {V : Type} [DecidableEq V] [Fintype V]

theorem reduced_pos (U : Finset V) {ρ : Mat (Config V)} (h : ρ.PosSemidef) :
    (reducedOn U ρ).PosSemidef := by
  let e (z : Config {i : V // i ∉ U}) (x : Config ↥U) := (splitString U).symm (x,z)
  have hs : reducedOn U ρ = ∑ z, ρ.submatrix (e z) (e z) := by
    ext x y
    rw [Matrix.sum_apply]
    rfl
  rw [hs]
  generalize (univ : Finset (Config {i : V // i ∉ U})) = S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact PosSemidef.zero
  | @insert z S hz ih =>
    rw [sum_insert hz]
    exact (h.submatrix (e z)).add ih

theorem reduced_trace (U : Finset V) (ρ : Mat (Config V)) :
    (reducedOn U ρ).trace = ρ.trace := by
  rw [Matrix.trace,Matrix.trace,←Equiv.sum_comp (splitString U).symm,Fintype.sum_prod_type]
  rfl

omit [Fintype V] in
theorem exchange_split (U : Finset V) (H : Finset ↥U)
    (i j : Config ↥U) (x y : Config {k : V // k ∉ U}) :
    let J := (splitString U).symm
    exchangeSites (H.image Subtype.val) (J (i,x),J (j,y)) =
      (J (patched H i j,x),J (patched H j i,y)) := by
  intro J
  have hi (k : V) (hk : k ∈ U) : k ∈ H.image Subtype.val ↔ (⟨k,hk⟩ : ↥U) ∈ H := by
    refine ⟨?_,fun h => mem_image_of_mem Subtype.val h⟩
    intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact hv
  have hn (k : V) (hk : k ∉ U) : k ∉ H.image Subtype.val := by
    intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact hk v.2
  ext k <;> by_cases h : k ∈ U
  · simp [J,splitString,Equiv.piEquivPiSubtypeProd,exchangeSites,patched,h,hi k h]
  · simp [J,splitString,Equiv.piEquivPiSubtypeProd,exchangeSites,patched,h,hn k h]
  · simp [J,splitString,Equiv.piEquivPiSubtypeProd,exchangeSites,patched,h,hi k h]
  · simp [J,splitString,Equiv.piEquivPiSubtypeProd,exchangeSites,patched,h,hn k h]

theorem trace_reduced_swap (U : Finset V) (H : Finset ↥U) (ρ : Mat (Config V)) :
    (((reducedOn U ρ) ⊗ₖ (reducedOn U ρ)) * partialSwap H).trace =
      ((ρ ⊗ₖ ρ) * partialSwap (H.image Subtype.val)).trace := by
  let J := (splitString U).symm
  rw [trace_contraction,trace_contraction,Fintype.sum_prod_type,Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp J,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  conv_rhs =>
    arg 2
    ext x
    rw [← Equiv.sum_comp J,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [J,exchange_split,kroneckerMap_apply,reducedOn,Matrix.of_apply,sum_mul_sum]
  rfl

theorem density_pos (ψ : State V) : (density ψ).PosSemidef := by
  let A : Matrix (Config V) Unit ℂ := Matrix.of fun x _ => ψ x
  have he : density ψ = A * Aᴴ := by
    ext x y
    simp [density,A,mul_apply]
  rw [he]
  exact posSemidef_self_mul_conjTranspose _

theorem pure_trace (ψ : State V) (H : Finset V) :
    ((density ψ ⊗ₖ density ψ) * partialSwap H).trace =
      ((asDensity ψ ⊗ₖ asDensity ψ) * F H).trace := by
  let e : TwoStrings V ≃ Paper.ShellCut.Copies V :=
    ⟨fun z => ((z.1,()),(z.2,())),fun z => (z.1.1,z.2.1),fun _ => rfl,fun _ => rfl⟩
  rw [trace_contraction,trace_mul_comm _ (F H),Matrix.trace,←Equiv.sum_comp e]
  apply sum_congr rfl
  intro z _
  rw [diag_apply,mul_apply]
  simp only [F_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true]
  rfl

theorem marginal_trace (U : Finset V) (ψ : State V) :
    (((reducedOn U (density ψ)) ⊗ₖ (reducedOn U (density ψ))) * observation ↥U).trace =
      ((asDensity ψ ⊗ₖ asDensity ψ) * O U).trace := by
  rw [observation,O,Matrix.mul_sum,Matrix.mul_sum,trace_sum,trace_sum]
  have hj : Function.Injective (fun H : Finset ↥U => H.image Subtype.val) :=
    image_injective Subtype.val_injective
  have hr : univ.image (fun H : Finset ↥U => H.image Subtype.val) = U.powerset := by
    ext H
    rw [mem_powerset]
    refine ⟨?_,fun h => mem_image.mpr ⟨univ.filter (fun v : ↥U => v.val ∈ H),mem_univ _,?_⟩⟩
    · intro h
      obtain ⟨S,_,rfl⟩ := mem_image.mp h
      intro i hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hi
      exact v.2
    ext i
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hv).2
    intro hi
    exact mem_image.mpr ⟨⟨i,h hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  rw [← sum_subset (subset_univ U.powerset)]
  · rw [←hr,sum_image hj.injOn]
    refine sum_congr rfl fun H _ => ?_
    have hs : H.image Subtype.val ⊆ U := by
      intro i hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hi
      exact v.2
    rw [Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,
      trace_reduced_swap,pure_trace,seed_univ,Fintype.card_coe,seed_value,if_pos hs]
  intro H _ hh
  simp [seed_value,show ¬ H ⊆ U from fun h => hh (mem_powerset.mpr h)]

theorem marginal_collision (U : Finset V) (ψ : State V) :
    (∫ W, (2:ℝ)^U.card * ∑ r, probability (reducedOn U (density ψ)) W r^2
      ∂inputHaar ↥U : ℝ) = traceTest ψ (O U) := by
  have h := normalized_collision (reduced_pos U (density_pos ψ))
  rw [marginal_trace,Fintype.card_coe] at h
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re h)

end Basis

end
end Paper.ReviewSlide
