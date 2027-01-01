import Paper.RouteSwapTensorPhysical
import Paper.RouteMaskCircuit

/-!
# The displayed conditional trace in S11

We write the chronological retained circuit and the Z observable as
matrices on the same register used by the rectangular signed Paulis.
This identifies the physical gate integral for each density matrix,
including the off-diagonal terms of an entangled input.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset Matrix FinalLayer MeasureTheory Paper.HaarMeasure Paper.Circuit
open Paper.ShellCut Paper.LightCone Paper.DepthProof.Conditional
open scoped Classical ComplexOrder
noncomputable section

namespace Transport

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d)

def chronological (U : Gates C) :=
  C.indices.attach.map fun k =>
    let g := (Paper.CycleCircuit.edges σ L d).get k.1
    (g.1,g.2,U ⟨k.1,C.index_mem.mp k.2⟩)

theorem chronological_proper (U : Gates C) :
    ∀ g ∈ chronological C U, g.1 ≠ g.2.1 := by
  intro g hg
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  exact (Paper.CycleCircuit.edges_proper (List.get_mem _ k.1)).1

def G (U : Gates C) : Mat (Register C.Wire C.Aux) :=
  let e := (splitConfig C.touched).symm
  (Paper.RouteMask.circuitMatrix (chronological C U)).submatrix e e

def fullZ (T : Finset (Site L)) : Mat (Config (Site L)) :=
  diagonal fun x => ((∏ v ∈ T, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ)

def Z (T : Finset (Site L)) : Mat (Register C.Wire C.Aux) :=
  let e := (splitConfig C.touched).symm
  (fullZ T).submatrix e e

theorem G_unitary (U : Gates C) : G C U ∈ unitary (Mat (Register C.Wire C.Aux)) := by
  obtain ⟨hl,hr⟩ := Paper.RouteMask.circuit_unitary _ (chronological_proper C U)
  rw [Matrix.star_eq_conjTranspose] at hl hr
  simp only [unitary.mem_iff,G,Matrix.star_eq_conjTranspose,conjTranspose_submatrix,
    submatrix_mul_equiv,hl,hr,submatrix_one_equiv,and_self]

theorem Z_hermitian (T : Finset (Site L)) : (Z C T).IsHermitian := by
  have h : (fullZ T).IsHermitian := by
    unfold IsHermitian fullZ
    rw [diagonal_conjTranspose]
    ext x y
    simp [diagonal_apply]
  exact h.submatrix _

theorem trace_real {ρ : Mat (Register C.Wire C.Aux)} (hρ : ρ.PosSemidef)
    (T : Finset (Site L)) (U : Gates C) :
    (ρ * ((G C U)ᴴ * Z C T * G C U)).trace =
      ((ρ * ((G C U)ᴴ * Z C T * G C U)).trace.re : ℂ) := by
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,hρ.1.eq,
    conjTranspose_mul,conjTranspose_mul,(Z_hermitian C T).eq,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc (G C U)ᴴ,trace_mul_comm]

theorem pure_evolution (U : Gates C) (ψ : State (Site L)) :
    G C U * jointDensity (vector C ψ) * (G C U)ᴴ =
    jointDensity (vector C (Paper.DepthProof.Conditional.evolve C U ψ)) := by
  let e := (splitConfig C.touched).symm
  have he (φ : State (Site L)) : jointDensity (vector C φ) =
      (Paper.BasisTrace.pureDensity φ).submatrix e e := rfl
  simp only [he,G,conjTranspose_submatrix,e,submatrix_mul_equiv]
  rw [← Matrix.star_eq_conjTranspose,Paper.RouteMask.density_action _ (chronological_proper C U)]
  rfl

theorem pure_Z (T : Finset (Site L)) (ψ : State (Site L)) :
    (jointDensity (vector C ψ) * Z C T).trace = innerState ψ (applyZ T ψ) := by
  let e := (splitConfig C.touched).symm
  change ((Paper.BasisTrace.pureDensity ψ).submatrix e e * (fullZ T).submatrix e e).trace = _
  rw [submatrix_mul_equiv,Matrix.trace,innerState,← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  simp only [diag_apply,submatrix_apply,fullZ,mul_diagonal,Paper.BasisTrace.pureDensity,
    of_apply,applyZ]
  ring

theorem pure_observable (T : Finset (Site L)) (ψ : State (Site L)) (U : Gates C) :
    (jointDensity (vector C ψ) * ((G C U)ᴴ * Z C T * G C U)).trace.re =
      observed C T ψ U := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
    pure_evolution,pure_Z]
  rfl

theorem ensemble_observable (T : Finset (Site L)) (ρ : Ensemble L) (U : Gates C) :
    (density C ρ * ((G C U)ᴴ * Z C T * G C U)).trace.re = mixedObservation C T ρ U := by
  simp only [density,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    pure_observable,mixedObservation]

variable (M : Finset (Site L)) (keep : Finset ↥(C.allowed ∩ M) → Prop)

/-- The integral on the right of the conditional bound, for one fixed matrix.
The trace is real by `trace_real`. -/
def matrixMoment (ρ : Mat (Register C.Wire C.Aux)) : ℝ :=
  ∫ U, ∑ X ∈ univ.filter keep,
    (ρ * ((G C U)ᴴ * Z C (X.image Subtype.val) * G C U)).trace.re ^ 2
    ∂circuitHaar ↥C.retained

theorem matrix_transport {ρ : Mat (Register C.Wire C.Aux)} (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) : matrixMoment C M keep ρ = value C M keep ρ := by
  obtain ⟨μ,rfl⟩ := density_onto C hρ ht
  rw [← mixed_transport]
  simp only [matrixMoment,mixedCost,ensemble_observable]

theorem matrix_range :
    matrixMoment C M keep '' {ρ | ρ.PosSemidef ∧ ρ.trace = 1} =
      Set.range (mixedCost C M keep) := by
  rw [range_eq]
  exact Set.image_congr fun _ h => matrix_transport C M keep h.1 h.2

end Transport

open Paper.DepthGeometry Transport

variable {L d ℓ r : ℕ} (F : Family L d ℓ (Fin r)) (σ : ℕ → Fin 4)
  (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ) (M : Finset (Site L))
  (allow : Fin r → Labels → Prop)

/-- A fixed trace-one positive matrix occurs on both sides. -/
theorem matrix_tensor (h : Nonempty (F.cut σ hw).Wire)
    {ρ : Mat (Register (F.cut σ hw).Wire (F.cut σ hw).Aux)}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    matrixMoment (F.cut σ hw) M (F.Accept allow) ρ =
      ∑ a, patternMoment F σ hw M allow h ρ a := by
  rw [matrix_transport _ _ _ hρ ht,value_eq _ _ _ h,pairedCost_eq]

/-- SM 2956–2963 and 2984, with the explicit trace against the retained
circuit and its adjoint, for arbitrary entanglement and any number of boxes. -/
theorem conditional_trace (hσ : Cyclic σ) (hs : ∀ i X, allow i X → X ⊆ F.A i) :
    let R := matrixMoment (F.cut σ hw) M (F.Accept allow) ''
      {ρ | ρ.PosSemidef ∧ ρ.trace = 1}
    (avgNorm (flipMeasure σ L d M)
      (scaleCoeff (table σ L d M) (fun S => if F.Accept allow S then 1 else 0))) ^ 2 ≤ sSup R ∧
    sSup R ≤ ∏ i, ((2 : ℝ) ^ (F.J σ i).card * mass d (F.V i).sites (F.A i) (F.J σ i)
      (backward σ L d (F.V i) (F.I i)) (allow i)) := by
  dsimp only
  rw [matrix_range]
  exact conditional_comparison F σ hw M allow hσ hs

end
end Paper.RouteSwapTensor
