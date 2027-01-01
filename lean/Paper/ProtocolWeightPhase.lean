import Paper.ProtocolWeightTerminal
import Paper.AllToAllOrthogonal

/-!
# SM S9. Terminal Z instructions in a patch program

A fault label may expand to several single-wire instructions. If its
only nonidentity factors are Z, applying this list after the final
gates preserves each computational-basis probability.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight

open Finset Paper.Circuit Paper.AllToAll Paper.Empirical.Patch FinalLayer
open Paper.RouteEstimates.Sycamore
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def OnlyZ (gs : List (Local V)) := ∀ g ∈ gs, ∃ i, g = Local.single i (pauliGate 3)

omit [Fintype V] in
theorem z_norm (ψ : State V) (i : V) (x : Config V) :
    ‖applySingle i (pauliGate 3) ψ x‖ = ‖ψ x‖ := by
  rw [applySingle,sum_eq_single (x i)]
  · rw [Function.update_eq_self,norm_mul]
    have h (a : Qubit) : ‖(pauliGate 3).val a a‖ = 1 := by
      fin_cases a <;> simp [pauliGate,pauli]
    rw [h,one_mul]
  · intro a _ ha
    have he (b c : Qubit) (hn : b ≠ c) : (pauliGate 3).val b c = 0 := by
      fin_cases b <;> fin_cases c <;> first | exact (hn rfl).elim | simp [pauliGate,pauli]
    exact mul_eq_zero_of_left (he _ _ (Ne.symm ha)) _
  · simp

omit [Fintype V] in
theorem z_born (ψ : State V) {gs : List (Local V)} (hg : OnlyZ gs) :
    bornProb (gs.foldl action ψ) = bornProb ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨i,rfl⟩ := hg g (by simp)
    rw [List.foldl_cons,ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    funext x
    rw [action,bornProb,bornProb,z_norm]

namespace Device

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (M : Device A)

def finalIndex := layerIndex M.depth (Fin.last (2*M.depth.val))

def TerminalZ (G : Schedule A M.layer V) :=
  ∀ x : ∀ i : ↥(locations M.layer M.finalIndex), A i,
    (∀ i : ↥(locations M.layer M.finalIndex), x i ∈ M.phase i) → ∃ zs, OnlyZ zs ∧
      G M.finalIndex x = G M.finalIndex (fun i => M.z i) ++ zs

def noisy (base : Fin 81 → List (Local V)) (faults : ∀ i, A i → List (Local V)) :
    Schedule A M.layer V :=
  fun t u => base t ++ (univ : Finset ↥(locations M.layer t)).toList.flatMap
    (fun i : ↥(locations M.layer t) => faults i (u i))

omit [Fintype V] [DecidableEq V] [DecidableEq I] [∀ i, DecidableEq (A i)] in
theorem terminal_noisy (base : Fin 81 → List (Local V))
    (faults : ∀ i, A i → List (Local V)) (hz : ∀ i, faults i (M.z i) = [])
    (hZ : ∀ i a, a ∈ M.phase i → OnlyZ (faults i a)) :
    M.TerminalZ (M.noisy base faults) := by
  intro x hx
  refine ⟨(univ : Finset ↥(locations M.layer M.finalIndex)).toList.flatMap
    (fun i : ↥(locations M.layer M.finalIndex) => faults i (x i)),?_,?_⟩
  · intro g hg
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
    exact hZ i _ (hx i) g hi
  · simp [noisy,hz]

end Device
end
end Paper.ProtocolWeight
