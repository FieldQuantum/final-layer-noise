import Paper.ProtocolWeightMean

/-!
# SM S9. Computing the analytic weight of the terminal Z stratum

Only the final layer of the deepest circuit may carry nonidentity
labels in this set. At every earlier location the unique allowed
label is the identity. The mass factors over all locations.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Conditional
open Paper.RouteEstimates
noncomputable section

structure Device {I : Type} [Fintype I] (A : I → Type)
    [∀ i, Fintype (A i)] where
  depth : Fin 41
  layer : I → Fin 81
  schedule : ∀ i, (layer i).val ≤ 2 * depth.val
  p : ∀ i, A i → ℝ
  z : ∀ i, A i
  phase : ∀ i, Finset (A i)
  identity : ∀ i, z i ∈ phase i
  nonneg : ∀ i a, 0 ≤ p i a
  total : ∀ i, ∑ a, p i a = 1
  clear : 0 < product p z
  fault : product p z < 1

namespace Device

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (M : Device A)

def allowed (i : I) :=
  if (M.layer i).val = 2*M.depth.val then M.phase i else {M.z i}

def H := univ.filter (fun x : ∀ i, A i => ∀ i, x i ∈ M.allowed i)

theorem mem_H (x : ∀ i, A i) : x ∈ M.H ↔ ∀ i, x i ∈ M.allowed i := by simp [H]

theorem clear_mem : M.z ∈ M.H := by
  refine (M.mem_H M.z).mpr fun i => ?_
  simp only [allowed]
  split
  · exact M.identity _
  · exact mem_singleton_self _

def plan : Plan (∀ i, A i) where
  p := product M.p
  z := M.z
  H := M.H
  nonneg := nonneg_product M.nonneg
  total := sum_product M.total
  fault := M.fault
  clear := M.clear_mem
  positive := M.clear.trans_le
    (single_le_sum (f := product M.p) (fun x _ => nonneg_product M.nonneg x) M.clear_mem)

theorem alpha_product : M.plan.α = ∏ i, M.p i (M.z i) := rfl

theorem mass_product : M.plan.h = ∏ i, ∑ a ∈ M.allowed i, M.p i a := by
  change (∑ x ∈ M.H, product M.p x) = _
  have he (i : I) : (∑ a ∈ M.allowed i, M.p i a) =
      ∑ a, if a ∈ M.allowed i then M.p i a else 0 := by rw [← sum_filter]; simp
  simp_rw [he]
  rw [Fintype.prod_sum,H,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i h
    exact prod_congr rfl fun i _ => (if_pos (h i)).symm
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

theorem terminal_mass :
    M.plan.h = ∏ i, if (M.layer i).val = 2*M.depth.val then
      ∑ a ∈ M.phase i, M.p i a else M.p i (M.z i) := by
  rw [M.mass_product]
  apply prod_congr rfl
  intro i _
  unfold allowed
  split <;> simp

theorem earlier {x : ∀ i, A i} (hx : x ∈ M.H) (i : I)
    (hi : (M.layer i).val < 2*M.depth.val) : x i = M.z i := by
  have h := (M.mem_H _).mp hx i
  simpa [allowed,hi.ne] using h

theorem terminal {x : ∀ i, A i} (hx : x ∈ M.H) (i : I)
    (hi : (M.layer i).val = 2*M.depth.val) : x i ∈ M.phase i := by
  have h := (M.mem_H _).mp hx i
  simpa [allowed,hi] using h

theorem clean_prefix {x : ∀ i, A i} (hx : x ∈ M.H) {d : Fin 41} (hd : d < M.depth) :
    portion (through M.layer d) x = portion (through M.layer d) M.z := by
  funext i
  have := (mem_filter.mp i.property).2
  exact M.earlier hx i (by omega)

end Device
end
end Paper.ProtocolWeight
