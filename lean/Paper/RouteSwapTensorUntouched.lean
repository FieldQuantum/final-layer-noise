import Paper.RouteSwapTensorMatrix
import Paper.RouteSwapTensorFactors

/-!
# Setting aside the untouched observable in SM 2971

The physical circuit acts as the identity on the entire auxiliary register.
Thus the same diagonal observable can be moved from the output to the
input before taking any conditional trace.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor

open Finset Matrix FinalLayer Paper.Circuit Paper.LightCone Paper.ShellCut MeasureTheory
open Paper.CircuitDisintegration Paper.DepthProof.Conditional Paper.HaarMeasure
open scoped Classical Kronecker ComplexOrder
noncomputable section

namespace Transport

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d)

theorem G_identity (U : Gates C) :
    G C U = Paper.RouteMask.circuitMatrix (gateTable C (fun j => U (positions C j))) ⊗ₖ
      (1 : Mat C.Aux) := by
  let W : Table C := fun j => U (positions C j)
  have hu : draw C W = U := by
    funext k
    simp [draw,W]
  ext ⟨x,b⟩ ⟨y,c⟩
  let e : Register C.Wire C.Aux ≃ Config (Site L) := (splitConfig C.touched).symm
  let φ : State (Site L) := fun v => if v = e (y,c) then 1 else 0
  have hv : (fun z => vector C φ z b) =
      fun z => (1 : Mat C.Aux) b c * (if z = y then (1 : ℂ) else 0) := by
    funext z
    change (if e (z,b) = e (y,c) then (1 : ℂ) else 0) = _
    by_cases h : b = c <;> simp [h,Matrix.one_apply]
  change vector C (Paper.DepthProof.Conditional.evolve C U φ) x b =
    applyGateList (gateTable C W) (fun z => if z = y then 1 else 0) x * (1 : Mat C.Aux) b c
  have he := congrFun (gateTable_vector C W φ b) x
  rw [hv,applyGateList_smul,hu] at he
  exact he.symm.trans (mul_comm _ _)

theorem G_commutes (U : Gates C) (z : C.Aux → ℝ) :
    Commute (G C U) (signOperator C.Wire z) := by
  rw [Commute,SemiconjBy,G_identity]
  ext ⟨x,b⟩ ⟨y,c⟩
  by_cases h : b = c <;>
    simp [signOperator,mul_diagonal,diagonal_mul,Matrix.one_apply,h,mul_comm]

variable (M : Finset (Site L)) (a : C.Pattern M)

theorem Z_idle : Z C (a.image Subtype.val) = signOperator C.Wire (C.sign M a) := by
  simp only [Z,fullZ,signOperator,submatrix_diagonal_equiv]
  rw [diagonal_eq_diagonal_iff]
  rintro ⟨x,b⟩
  change ((∏ v ∈ a.image Subtype.val, if C.merge x b v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) = _
  rw [prod_image (fun _ _ _ _ h => Subtype.ext h)]
  exact congrArg Complex.ofReal (prod_congr rfl fun v _ => by simp [Cut.merge,v.2.2])

theorem Z_separate (S : Finset C.Wire) :
    Z C (sites C M a S) = Z C (S.image Subtype.val) * Z C (a.image Subtype.val) := by
  simp only [Z,fullZ,submatrix_diagonal_equiv,diagonal_mul_diagonal]
  rw [diagonal_eq_diagonal_iff]
  rintro ⟨x,b⟩
  simp only [Function.comp_apply,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have hd : Disjoint (S.image Subtype.val) (a.image Subtype.val) := by
    apply disjoint_left.mpr
    intro v hv ha
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    obtain ⟨u,_,hu⟩ := mem_image.mp ha
    exact u.2.2 (hu.symm ▸ w.2)
  exact prod_union hd

theorem set_aside (U : Gates C) (S : Finset C.Wire) :
    (G C U)ᴴ * Z C (sites C M a S) * G C U =
      (G C U)ᴴ * Z C (S.image Subtype.val) * G C U * signOperator C.Wire (C.sign M a) := by
  rw [Z_separate,Z_idle]
  simp only [Matrix.mul_assoc,(G_commutes C U (C.sign M a)).eq]

variable (keep : Finset ↥(C.allowed ∩ M) → Prop)

/-- The physical integral for a fixed idle pattern. -/
def fixedMoment (ρ : Mat (Register C.Wire C.Aux)) : ℝ :=
  ∫ U, ∑ S ∈ C.family M keep a,
    (ρ * ((G C U)ᴴ * Z C (S.image Subtype.val) * G C U *
      signOperator C.Wire (C.sign M a))).trace.re ^ 2 ∂circuitHaar ↥C.retained

theorem fixed_transport {ρ : Mat (Register C.Wire C.Aux)}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    fixedMoment C M a keep ρ =
      ∑ q, input C M keep a q * (ρ * jointPauli q (C.sign M a)).trace.re ^ 2 := by
  obtain ⟨μ,rfl⟩ := density_onto C hρ ht
  simp only [fixedMoment,← set_aside,ensemble_observable]
  rw [integral_finset_sum _ (fun _ _ => observation_integrable C μ _)]
  simp_rw [← moment_start,pattern_transport]

theorem matrix_split {ρ : Mat (Register C.Wire C.Aux)}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    matrixMoment C M keep ρ = ∑ D, fixedMoment C M D keep ρ := by
  rw [matrix_transport C M keep hρ ht]
  exact sum_congr rfl fun D _ => (fixed_transport C M D keep hρ ht).symm

end Transport

open Paper.DepthGeometry Transport

variable {L d ℓ r : ℕ} (F : Family L d ℓ (Fin r)) (σ : ℕ → Fin 4)
  (hw : ∀ t b, 2 * remaining σ d t b + 1 < ℓ) (M : Finset (Site L))
  (allow : Fin r → Labels → Prop) (h : Nonempty (F.cut σ hw).Wire)
  (a : (F.cut σ hw).Pattern M) {ρ : Mat (Register (F.cut σ hw).Wire (F.cut σ hw).Aux)}

/-- A fixed tuple of idle choices, before any sum over untouched outputs.
The same matrix pairs with every word in the rectangular tensor product. -/
theorem fixed_tensor (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    fixedMoment (F.cut σ hw) M a (F.Accept allow) ρ = patternMoment F σ hw M allow h ρ a ∧
    patternMoment F σ hw M allow h ρ a ≤
      ∏ i, cost F σ hw M allow h i (sectionOf (idleTag F σ hw M) a i) := by
  refine ⟨?_,pattern_bound F σ hw M allow h hρ ht a⟩
  rw [fixed_transport _ _ _ _ hρ ht]
  simp only [input,serial,dif_pos h]
  exact word_pattern_eq F σ hw M allow h a

end
end Paper.RouteSwapTensor
