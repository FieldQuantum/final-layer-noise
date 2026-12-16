import FinalLayer.Links

/-! Counting connected sets by exposing an independent fair bit at each vertex. Fixing an occupied component of size k pins down at most 9k bits, and components rooted at a common vertex give disjoint events. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

abbrev Point := ℕ × ℕ

def grid (n : ℕ) := range n ×ˢ range n

def touch (x y : Point) : Prop :=
  x.1 ≤ y.1+1 ∧ y.1 ≤ x.1+1 ∧ x.2 ≤ y.2+1 ∧ y.2 ≤ x.2+1

def side (x y : Point) : Prop := touch x y ∧ (x.1 = y.1 ∨ x.2 = y.2)

theorem touch_symm {x y : Point} (h : touch x y) : touch y x :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem side_symm {x y : Point} (h : side x y) : side y x :=
  ⟨touch_symm h.1, h.2.imp Eq.symm Eq.symm⟩

theorem grid_mem {n : ℕ} {x : Point} : x ∈ grid n ↔ x.1 < n ∧ x.2 < n := by
  simp [grid]

def patch (x : Point) :=
  Icc (x.1-1) (x.1+1) ×ˢ Icc (x.2-1) (x.2+1)

theorem patch_mem {x y : Point} : y ∈ patch x ↔ touch x y := by
  simp only [patch,mem_product,mem_Icc,touch]
  omega

theorem neighborhood_size (C : Finset Point) : (C.biUnion patch).card ≤ 9*C.card := by
  have he : ∀ x ∈ C, (patch x).card ≤ 9 := by
    intro x _
    rw [patch,card_product,Nat.card_Icc,Nat.card_Icc]
    exact Nat.mul_le_mul (show x.1+1+1-(x.1-1) ≤ 3 by omega)
      (show x.2+1+1-(x.2-1) ≤ 3 by omega)
  exact card_biUnion_le.trans ((sum_le_sum he).trans (by simp [mul_comm]))

def variants (D C : Finset Point) :=
  (D \ C.biUnion patch).powerset.image (fun T => C ∪ T)

theorem variant_card (D C : Finset Point) :
    (variants D C).card = 2^(D \ C.biUnion patch).card := by
  unfold variants
  rw [card_image_of_injOn,card_powerset]
  intro A hA B hB he
  have hx (T : Finset Point) (hT : T ∈ (D \ C.biUnion patch).powerset) : (C ∪ T) \ C = T := by
    ext x
    have h : x ∈ T → x ∉ C := fun h₁ h₂ =>
      (mem_sdiff.mp (mem_powerset.mp hT h₁)).2 (mem_biUnion.mpr
        ⟨x,h₂,patch_mem.mpr (by unfold touch; omega)⟩)
    simp only [mem_sdiff,mem_union]
    tauto
  change C ∪ A = C ∪ B at he
  exact (hx A hA).symm.trans ((congrArg (fun T => T \ C) he).trans (hx B hB))

theorem variant_root {D C S : Finset Point} {x : Point}
    (hi : island touch C) (hx : x ∈ C) (hs : S ∈ variants D C) :
    piece touch S x = C := by
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hs
  have hsep : ∀ a ∈ C, ∀ b ∈ C ∪ T, touch a b → b ∈ C := by
    intro a ha b hb he
    rcases mem_union.mp hb with h | h
    · exact h
    exact False.elim ((mem_sdiff.mp (mem_powerset.mp ht h)).2
      (mem_biUnion.mpr ⟨a,ha,patch_mem.mpr he⟩))
  have hc : ConstantOnEdges touch (C ∪ T) (fun y => y ∈ C) :=
    fun a ha b hb he => ⟨fun h => hsep a h b hb he,fun h => hsep b h a ha (touch_symm he)⟩
  ext b
  exact ⟨fun h => ((piece_mem.mp h).2 _ hc).mp hx,fun h =>
    (island_closed hi (show C ⊆ C ∪ T from subset_union_left) hx h).mp
      (piece_self (mem_union_left _ hx))⟩

theorem rooted_mass (D : Finset Point) (x : Point) (L : Finset (Finset Point))
    (hl : ∀ C ∈ L, C ⊆ D ∧ island touch C ∧ x ∈ C) :
    (∑ C ∈ L, (1/512:ℝ)^C.card) ≤ 1 := by
  have hs : L.biUnion (variants D) ⊆ D.powerset := by
    intro A ha
    obtain ⟨C,hc,h⟩ := mem_biUnion.mp ha
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (union_subset (hl C hc).1 ((mem_powerset.mp ht).trans sdiff_subset))
  have hd : (↑L : Set (Finset Point)).PairwiseDisjoint (variants D) := by
    intro A ha B hb hn
    apply disjoint_left.mpr
    intro S h₁ h₂
    exact hn ((variant_root (hl A ha).2.1 (hl A ha).2.2 h₁).symm.trans
      (variant_root (hl B hb).2.1 (hl B hb).2.2 h₂))
  have hu := card_le_card hs
  rw [card_biUnion hd,card_powerset] at hu
  have hu' : (∑ C ∈ L, ((variants D C).card:ℝ)) ≤ 2^D.card := by exact_mod_cast hu
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^D.card)
  rw [one_mul,sum_mul]
  apply le_trans _ hu'
  apply sum_le_sum
  intro C _
  have hh : D.card ≤ 9*C.card + (D \ C.biUnion patch).card := by
    have he : D ⊆ C.biUnion patch ∪ (D \ C.biUnion patch) := by
      intro y hy
      simp only [mem_union,mem_sdiff]
      tauto
    exact (card_le_card he).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (neighborhood_size C) _))
  rw [variant_card,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
  have hh' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh
  rw [pow_add,pow_mul] at hh'
  norm_num at hh'
  exact hh'

end
end FinalLayer
