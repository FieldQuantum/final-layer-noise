import Paper.RouteEstimatesStrata

/-!
# SM S9. A finite list of visible trajectories with an analytic clear branch

The list contains B independent full-depth trajectories conditioned on
at least one fault. H includes the clear record and known invisible
records. Draw a branch with probability proportional to its assigned
weight. A draw from the normalized weights needs its total weight W
as a multiplier, including in a batch with no visible records.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight

open Finset Paper.ObservableMean Paper.Empirical.Conditional
noncomputable section

structure Plan (X : Type) [Fintype X] where
  p : X → ℝ
  z : X
  H : Finset X
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
  fault : p z < 1
  clear : z ∈ H
  positive : 0 < ∑ x ∈ H, p x

abbrev Branch (B : ℕ) := Option (Fin B)

namespace Plan

variable {X : Type} [Fintype X] [DecidableEq X] (P : Plan X) {B : ℕ}

def α := P.p P.z

def h := ∑ x ∈ P.H, P.p x

def cache (B : ℕ) := iid (except P.p P.z) (M := B)

def select (t : Fin B → X) (b : Branch B) :=
  match b with
  | none => P.z
  | some j => t j

def weight (t : Fin B → X) (b : Branch B) : ℝ :=
  match b with
  | none => P.h
  | some j => if t j ∈ P.H then 0 else (1 - P.α) / B

def W (t : Fin B → X) := ∑ b, P.weight t b

def prob (t : Fin B → X) (b : Branch B) := P.weight t b / P.W t

theorem cache_sum (B : ℕ) : ∑ t, P.cache B t = 1 :=
  iid_sum (except_sum P.total P.fault) B

theorem cache_nonneg (t : Fin B → X) : 0 ≤ P.cache B t :=
  iid_nonneg (except_nonneg P.nonneg P.fault.le) t

theorem weight_nonneg (t : Fin B → X) (b : Branch B) : 0 ≤ P.weight t b := by
  cases b with
  | none => exact P.positive.le
  | some j =>
    simp only [weight]
    split
    · exact le_rfl
    · exact div_nonneg (sub_nonneg.mpr P.fault.le) (by positivity)

theorem W_pos (t : Fin B → X) : 0 < P.W t :=
  lt_of_lt_of_le P.positive (single_le_sum (f := P.weight t)
    (fun b _ => P.weight_nonneg t b) (mem_univ none))

theorem W_count (t : Fin B → X) :
    P.W t = P.h + (univ.filter (fun j => t j ∉ P.H)).card * ((1 - P.α) / B) := by
  rw [W,Fintype.sum_option]
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  simp [weight]

theorem prob_sum (t : Fin B → X) : ∑ b, P.prob t b = 1 := by
  unfold prob
  rw [← sum_div]
  exact div_self (P.W_pos t).ne'

theorem prob_nonneg (t : Fin B → X) (b : Branch B) : 0 ≤ P.prob t b :=
  div_nonneg (P.weight_nonneg t b) (P.W_pos t).le

theorem invisible_zero (t : Fin B → X) {j : Fin B} (hj : t j ∈ P.H) :
    P.prob t (some j) = 0 := by simp [prob,weight,hj]

theorem all_invisible (t : Fin B → X) (ht : ∀ j, t j ∈ P.H) :
    P.W t = P.h ∧ P.prob t none = 1 := by
  have he : P.W t = P.h := by simp [W_count,ht]
  exact ⟨he,by rw [prob,he,weight]; exact div_self P.positive.ne'⟩

end Plan
end
end Paper.ProtocolWeight
