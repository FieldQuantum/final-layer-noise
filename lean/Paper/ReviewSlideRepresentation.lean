import Paper.ReviewSlideProjector
import Paper.ReviewSlideMarginal

/-!
# Local matrices of the pulled projectors and the partial trace over unused wires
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

namespace Cut
open Matrix Paper.DepthProof.Moment Paper.AllToAll
variable {V : Type} [DecidableEq V] {H : Finset V}

abbrev Rest (H : Finset V) := Config {j : V // j ∉ H}

def join (H : Finset V) (x : Config ↥H) (z : Rest H) : Config V :=
  (splitString H).symm (x,z)

theorem join_eq (x : Config ↥H) (z : Rest H) {i : V} (hi : i ∈ H) :
    join H x z i = x ⟨i,hi⟩ := by
  simp [join,splitString,Equiv.piEquivPiSubtypeProd,hi]

theorem join_update (x : Config ↥H) (z : Rest H) {i : V} (hi : i ∈ H) (a : Qubit) :
    Function.update (join H x z) i a =
      join H (Function.update x ⟨i,hi⟩ a) z := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self,join_eq _ _ hi,Function.update_self]
  rw [Function.update_of_ne h]
  by_cases hj : j ∈ H
  · rw [join_eq _ _ hj,join_eq _ _ hj,Function.update_of_ne
      (show (⟨j,hj⟩ : ↥H) ≠ ⟨i,hi⟩ from fun he => h (congrArg Subtype.val he))]
  · simp [join,splitString,Equiv.piEquivPiSubtypeProd,hj]

def Represents (H : Finset V) (F : State V → State V) (A : Mat (Config ↥H)) : Prop :=
  ∀ (ψ : State V) (z : Rest H) (i : Config ↥H),
    F ψ (join H i z) = ∑ j, A i j * ψ (join H j z)

theorem identity (H : Finset V) : Represents H id 1 := by
  intro ψ z i
  simp [Matrix.one_apply]

theorem product {F G : State V → State V} {A B : Mat (Config ↥H)}
    (hF : Represents H F A) (hG : Represents H G B) : Represents H (F ∘ G) (A*B) := by
  intro ψ z i
  rw [Function.comp_apply,hF]
  simp only [hG ψ z,Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem record_matrix {R : Finset V} (hr : R ⊆ H) (r : ↥R → Bool) :
    ∃ A, Represents H (projectState R r) A := by
  let D (x : Config ↥H) : ℂ :=
    if ∀ j : ↥R, x ⟨j.1,hr j.2⟩ = boolToQubit (r j) then 1 else 0
  refine ⟨Matrix.diagonal D,?_⟩
  intro ψ z i
  simp only [projectState,show ∀ j : ↥R, join H i z j.1 = i ⟨j.1,hr j.2⟩
    from fun j => join_eq _ _ (hr j.2)]
  rw [show (∑ j, (Matrix.diagonal D) i j * ψ (join H j z)) =
      D i * ψ (join H i z) by simp [Matrix.diagonal_apply,ite_mul]]
  unfold D
  split <;> simp

theorem gate_matrix {e : V × V} (he : e.1 ∈ H ∧ e.2 ∈ H) (W : Gate EdgeSpace) :
    ∃ A, Represents H (applyGate e W) A := by
  let u : ↥H := ⟨e.1,he.1⟩
  let v : ↥H := ⟨e.2,he.2⟩
  let patch (i : Config ↥H) (a : EdgeSpace) :=
    Function.update (Function.update i v a.2) u a.1
  let A : Mat (Config ↥H) := Matrix.of fun i j =>
    ∑ a, if patch i a = j then W.val (i u,i v) a else 0
  refine ⟨A,?_⟩
  intro ψ z i
  simp only [applyGate,join_eq _ _ he.1,join_eq _ _ he.2,join_update _ _ he.2,
    join_update _ _ he.1,A,Matrix.of_apply,sum_mul]
  rw [sum_comm (s := univ) (t := (univ : Finset EdgeSpace))]
  simp [ite_mul,patch,u,v]

theorem circuit_matrix (gs : Circuit V) (hg : ∀ g ∈ gs, g.1 ∈ H ∧ g.2.1 ∈ H) :
    ∃ A, Represents H (applyGateList gs) A := by
  induction gs with
  | nil => exact ⟨1,identity H⟩
  | cons g gs ih =>
    obtain ⟨A,hA⟩ := ih (fun a ha => hg a (List.mem_cons_of_mem g ha))
    obtain ⟨B,hB⟩ := gate_matrix (e := (g.1,g.2.1)) (hg g List.mem_cons_self) g.2.2
    exact ⟨A*B,product hA hB⟩

theorem pull_matrix (gs : Circuit V) (hg : ∀ g ∈ gs, g.1 ∈ H ∧ g.2.1 ∈ H)
    {R : Finset V} (hr : R ⊆ H) (r : ↥R → Bool) :
    ∃ A, Represents H (pull gs R r) A := by
  obtain ⟨A,hA⟩ := circuit_matrix gs hg
  obtain ⟨B,hB⟩ := record_matrix hr r
  obtain ⟨C,hC⟩ := circuit_matrix (H := H) (gs.reverse.map fun g => (g.1,g.2.1,star g.2.2))
    (by
      intro g h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact hg a (List.mem_reverse.mp ha))
  exact ⟨C*(B*A),product hC (product hB hA)⟩

variable [Fintype V]

theorem contraction {F : State V → State V} {A : Mat (Config ↥H)}
    (hF : Represents H F A) (ψ : State V) :
    (A * reducedOn H (density ψ)).trace = innerState ψ (F ψ) := by
  rw [innerState,←Equiv.sum_comp (splitString H).symm,Fintype.sum_prod_type,Matrix.trace]
  apply sum_congr rfl
  intro i _
  simp only [diag_apply,Matrix.mul_apply,reducedOn,Matrix.of_apply,density,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  change _ = star (ψ (join H i z)) * F ψ (join H i z)
  rw [hF,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  unfold join
  ring

end Cut

end
end Paper.ReviewSlide
