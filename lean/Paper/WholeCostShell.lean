import Paper.WholeCostDefs

/-!
# Physical distance shells in SM S4

The exact-distance shell of a target on the finite lattice embeds into
the perimeter of a square of side 2r+1. This works at a corner or an edge
without adjoining any new physical sites.
-/
set_option autoImplicit false
namespace Paper.WholeCost

open Finset
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry

noncomputable section
variable {L d : ℕ}

/-- The physical maximum-coordinate distance. -/
def radius (i j : Site L) : ℕ :=
  max (natDist i.1.val j.1.val) (natDist i.2.val j.2.val)

/-- The maximum-coordinate distance between the two block indices. -/
def blockRadius (d : ℕ) (i j : Site L) : ℕ :=
  max (natDist (blockOf L d i).1 (blockOf L d j).1)
      (natDist (blockOf L d i).2 (blockOf L d j).2)

private def border (r : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 0 (2*r) ×ˢ Icc 0 (2*r)) \ (Icc 1 (2*r-1) ×ˢ Icc 1 (2*r-1))

private theorem border_card {r : ℕ} (hr : 0 < r) : (border r).card = 8*r := by
  have hs : Icc 1 (2*r-1) ⊆ Icc 0 (2*r) := by
    intro t ht
    have := mem_Icc.mp ht
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [border, card_sdiff (product_subset_product hs hs), card_product, card_product,
    Nat.card_Icc, Nat.card_Icc]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [show 2*k.succ-1 = 2*k+1 by omega]
  simp only [Nat.sub_zero, Nat.add_sub_cancel,Nat.succ_eq_add_one]
  exact Nat.sub_eq_of_eq_add (by ring)

theorem shell_card (i : Site L) (S : Finset (Site L)) {r : ℕ} (hr : 0 < r) :
    (S.filter fun j => radius i j = r).card ≤ 8*r := by
  rw [← border_card hr]
  apply card_le_card_of_injOn
    (fun j : Site L => (j.1.val+r-i.1.val,j.2.val+r-i.2.val))
  · intro j hj
    have hs := (mem_filter.mp hj).2
    simp only [border,mem_sdiff,mem_product,mem_Icc]
    unfold radius natDist at hs
    omega
  · intro j hj k hk he
    have hs := (mem_filter.mp hj).2
    have ht := (mem_filter.mp hk).2
    unfold radius natDist at hs ht
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem directional (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (i j : Site L) {R : ℕ} (hR : natDist (blockOf L d i).1 (blockOf L d j).1 ≤ R) :
    j.1.val - i.1.val ≤ side d * (R+1) := by
  have hi := (site_row_interval hd hN i).1
  have hj := (site_row_interval hd hN j).2
  have hidx : (blockOf L d j).1 + 1 ≤ (blockOf L d i).1 + (R+1) := by
    unfold natDist at hR
    omega
  have hu := (rowStart_mono (L := L) (d := d) hidx).trans
    (rowStart_gap hd hN (Nat.le_add_right _ _))
  rw [Nat.add_sub_cancel_left] at hu
  omega

private theorem first_axis (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (i j : Site L) {R : ℕ} (hR : natDist (blockOf L d i).1 (blockOf L d j).1 ≤ R) :
    natDist i.1.val j.1.val ≤ side d * (R+1) := by
  have h₁ := directional hd hN i j hR
  have h₂ := directional hd hN j i ((natDist_comm _ _).le.trans hR)
  unfold natDist
  omega

theorem radius_le (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (i j : Site L) :
    radius i j ≤ side d * (blockRadius d i j+1) :=
  max_le (first_axis hd hN i j (le_max_left _ _))
    (first_axis hd hN (i.2,i.1) (j.2,j.1) (le_max_right _ _))

end
end Paper.WholeCost
