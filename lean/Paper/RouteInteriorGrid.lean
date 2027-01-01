import Paper.SquareFarGeometry

/-!
# S8. The interior progression as an explicit set on the physical grid
-/

set_option autoImplicit false

namespace Paper.RouteInterior
open Finset Paper.Circuit Paper.SquareFar
noncomputable section

variable {L d : ℕ}

/-- Remove the boundary strip and start the progression at coordinate d.
Coordinates are zero-based. The grid is empty when L < 2d+1. -/
def axis (L d : ℕ) : Finset (Fin L) :=
  univ.filter fun x => x.val % (2*d+1) = d ∧ x.val + d < L

def grid (L d : ℕ) : Finset (Site L) := axis L d ×ˢ axis L d

theorem mem_axis {x : Fin L} : x ∈ axis L d ↔ x.val % (2*d+1) = d ∧ x.val + d < L := by
  simp [axis]

theorem axis_index {x : Fin L} (hx : x ∈ axis L d) :
    x.val = d + (2*d+1) * (x.val / (2*d+1)) ∧ x.val / (2*d+1) < L / (2*d+1) := by
  obtain ⟨hr,hb⟩ := mem_axis.mp hx
  have he := Nat.mod_add_div x.val (2*d+1)
  rw [hr] at he
  refine ⟨he.symm,?_⟩
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le (by omega),Nat.mul_comm,Nat.mul_succ]
  omega

theorem axis_card (L d : ℕ) : (axis L d).card = L / (2*d+1) := by
  let s := 2*d+1
  have hs : 0 < s := by unfold s; omega
  have hp : d < s := by unfold s; omega
  rw [← card_range (L / (2*d+1))]
  refine card_bij (fun x _ => x.val / s) (fun _ hx => mem_range.mpr (axis_index hx).2) ?_ ?_
  · intro x hx y hy he
    apply Fin.ext
    exact (axis_index hx).1.trans ((congrArg (fun a => d+s*a) he).trans (axis_index hy).1.symm)
  intro a ha
  have hab : s*(a+1) ≤ L := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hs).mp (mem_range.mp ha)
  rw [Nat.mul_succ] at hab
  have h : d + s*a + d < L := by unfold s at *; omega
  refine ⟨⟨d + s*a,by omega⟩,mem_axis.mpr ⟨?_,h⟩,?_⟩
  · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt hp)
  change (d+s*a)/s = a
  rw [Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt hp,zero_add]

theorem grid_card (L d : ℕ) : (grid L d).card = (L / (2*d+1))^2 := by
  rw [grid,card_product,axis_card,sq]

theorem grid_margins {x : Site L} (hx : x ∈ grid L d) :
    d ≤ x.1.val ∧ x.1.val+d < L ∧ d ≤ x.2.val ∧ x.2.val+d < L := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  exact ⟨(axis_index h₁).1.ge.trans' (Nat.le_add_right _ _),(mem_axis.mp h₁).2,
    (axis_index h₂).1.ge.trans' (Nat.le_add_right _ _),(mem_axis.mp h₂).2⟩

theorem grid_separated (L d : ℕ) : Separated d (grid L d) := by
  intro x hx y hy hne
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp hy
  exact lt_of_not_ge fun hd => hne (nearby_same_color (Prod.ext
    (Fin.ext ((mem_axis.mp hx₁).1.trans (mem_axis.mp hy₁).1.symm))
    (Fin.ext ((mem_axis.mp hx₂).1.trans (mem_axis.mp hy₂).1.symm))) hd)

/-- The density bound from interior packing transfers to the prescribed
residue class since the two cardinalities are exactly equal. -/
theorem grid_density (hL : 2*d+1 ≤ L) : L^2 ≤ 4 * colors d * (grid L d).card := by
  obtain ⟨_,_,_,hc,hs⟩ := interior_packing hL
  rwa [grid_card,←hc]

end
end Paper.RouteInterior
