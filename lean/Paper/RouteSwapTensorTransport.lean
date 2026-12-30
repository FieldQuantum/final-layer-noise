import Paper.DepthProofConditional
import Paper.ShellCutSupremum

/-!
# From the physical pre-twirl moment to the cut density

A total serial schedule on matchings also covers an empty wire type.
A normalized vector on all lattice sites is reindexed into the active
and auxiliary registers, with no product assumption.
-/

set_option autoImplicit false
namespace Paper.RouteSwapTensor.Transport

open Finset FinalLayer Paper.Circuit
open Paper.ShellCut Paper.LightCone
open scoped Classical ComplexOrder
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d)
  (M : Finset (Site L)) (keep : Finset ↥(C.allowed ∩ M) → Prop)

def serial : ℕ → Matching C.Wire :=
  if h : Nonempty C.Wire then fun j => {C.edge h j} else fun _ => ∅

def input (a : C.Pattern M) : Word C.Wire → ℝ :=
  evolve (serial C) (selected C.relaxedSites (fun _ : Fin 0 => ∅) (C.family M keep a))
    C.activeList.length

def value (ρ : Mat (Register C.Wire C.Aux)) : ℝ :=
  ∑ a : C.Pattern M, ∑ q, input C M keep a q *
    (ρ * jointPauli q (C.sign M a)).trace.re ^ 2

theorem input_nonneg (a : C.Pattern M) (p : Word C.Wire) : 0 ≤ input C M keep a p :=
  evolve_nonneg _ (fun _ => (selected_bound _ _ _ _).1) _ _

theorem value_eq (h : Nonempty C.Wire) : value C M keep = C.pairedCost M keep h := by
  unfold value input serial
  rw [dif_pos h]
  rfl

theorem empty_length (he : ¬ Nonempty C.Wire) : C.activeList.length = 0 := by
  by_contra h
  exact he ⟨(C.activeList.get ⟨0,Nat.pos_of_ne_zero h⟩).1⟩

def vector (ψ : State (Site L)) (x : Config C.Wire) (a : C.Aux) := ψ (C.merge x a)

theorem vector_norm (ψ : State (Site L)) :
    (∑ x, ∑ a, ‖vector C ψ x a‖ ^ 2) = normSqState ψ := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (splitConfig C.touched).symm (fun x => ‖ψ x‖ ^ 2)

/-- A gate-free cut still admits arbitrary density matrices on the untouched
sites. The sole active word is the identity. -/
theorem empty_bound (he : ¬ Nonempty C.Wire) {ρ : Mat (Register C.Wire C.Aux)}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    value C M keep ρ ≤ Fintype.card (C.Pattern M) := by
  have hb (a : C.Pattern M) (q : Word C.Wire) : input C M keep a q ≤ swapCoeff ∅ q := by
    rw [input,empty_length C he,evolve]
    refine (selected_bound _ _ _ _).2.trans ?_
    have hp : ∀ x, q x ≠ 0 → x ∈ (∅ : Finset C.Wire) := fun x => (he ⟨x⟩).elim
    unfold relaxed swapCoeff
    rw [if_pos hp,card_empty,pow_zero,prod_eq_one fun x _ => (he ⟨x⟩).elim]
  refine le_trans (b := ∑ _a : C.Pattern M, (1 : ℝ)) ?_ (by simp)
  exact sum_le_sum fun a _ => le_trans (sum_le_sum fun q _ =>
    mul_le_mul_of_nonneg_right (hb a q) (sq_nonneg _)) (density_swap hρ ht ∅ (C.sign_abs M a))

theorem impossible (he : ¬ Nonempty C.Wire) (hn : ∀ S, ¬ keep S)
    (ρ : Mat (Register C.Wire C.Aux)) : value C M keep ρ = 0 := by
  have hempty (a : C.Pattern M) : C.family M keep a = ∅ := by
    ext S
    simp [Cut.family,hn]
  simp [value,input,empty_length C he,evolve,selected,hempty]

end
end Paper.RouteSwapTensor.Transport
