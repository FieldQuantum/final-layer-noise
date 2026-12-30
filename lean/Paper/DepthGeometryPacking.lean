import Paper.DepthGeometryCellLocal
import Paper.DepthGeometryIntervals

/-!
# Multiplicity of enlarged cells and the charging of local changes
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open scoped Classical

variable {L M ℓ R : ℕ} {P : Partition L M ℓ}
  {p c c' : Point} {D S : Finset Point} {b : Bool}

def enlargement (P : Partition L M ℓ) (R : ℕ) (c : Point) : Box :=
  (P.tile c).enlarge L R

theorem enlarged_bounds (hℓ : 0 < ℓ) (hc : c ∈ grid M)
    (hp : p ∈ (enlargement P R c).sites) (b : Bool) :
    P.cut b (coord b c) ≤ coord b p + R ∧
    coord b p < P.cut b (coord b c + 1) + R := by
  have hh := Box.mem_axis.mp (Box.mem_sites.mp hp b)
  have hw := P.width b _ (coord_lt b hc)
  simp only [enlargement,Box.enlarge,Partition.tile] at hh
  omega

theorem overlap_distance (hR : 2*R+10 < ℓ) (hc : c ∈ grid M) (hc' : c' ∈ grid M)
    (hp : p ∈ (enlargement P R c).sites) (hp' : p ∈ (enlargement P R c').sites)
    (b : Bool) : coord b c' ≤ coord b c + 1 := by
  have h₁ := (enlarged_bounds (by omega) hc hp b).2
  have h₂ := (enlarged_bounds (by omega) hc' hp' b).1
  by_contra! h
  have := P.strict b h (coord_lt b hc').le
  omega

theorem overlap_fixed (hR : 2*R+10 < ℓ) (hc : c ∈ grid M) (hc' : c' ∈ grid M)
    (hp : p ∈ (enlargement P R c).sites) (hp' : p ∈ (enlargement P R c').sites)
    (hn : coord b p < 10 ∨ L ≤ coord b p + 10) : coord b c = coord b c' := by
  have hz : ∀ u ∈ grid M, p ∈ (enlargement P R u).sites →
      (coord b p < 10 → coord b u = 0) ∧
      (L ≤ coord b p + 10 → coord b u + 1 = M) := by
    intro u hu hpu
    obtain ⟨h₁,h₂⟩ := enlarged_bounds (by omega) hu hpu b
    have hg := coord_lt b hu
    constructor
    · intro h
      by_contra! he
      have := P.strict b (show 0 < coord b u by omega) hg.le
      omega
    · intro h
      by_contra! he
      have hh := P.strict b (show coord b u + 1 < M by omega) le_rfl
      rw [P.finish] at hh
      omega
  rcases hn with h | h
  · exact ((hz c hc hp).1 h).trans ((hz c' hc' hp').1 h).symm
  · exact Nat.add_right_cancel (((hz c hc hp).2 h).trans ((hz c' hc' hp').2 h).symm)



theorem overlap_parity (hR : 2*R+10 < ℓ) (hc : c ∈ grid M) (hc' : c' ∈ grid M)
    (hp : p ∈ (enlargement P R c).sites) (hp' : p ∈ (enlargement P R c').sites)
    (he : coord b c % 2 = coord b c' % 2) : coord b c = coord b c' := by
  have h₁ := overlap_distance hR hc hc' hp hp' b
  have h₂ := overlap_distance hR hc' hc hp' hp b
  omega

theorem weighted_multiplicity (hR : 2*R+10 < ℓ) (hD : D ⊆ grid M)
    (P : Partition L M ℓ) (e : Edge) :
    (D.filter fun c => e.1 ∈ (enlargement P R c).sites).card * edgeCost L e ≤ 4 := by
  let C := D.filter fun c => e.1 ∈ (enlargement P R c).sites
  have heq (u : Bool) (c : Point) (hc : c ∈ C) (c' : Point) (hc' : c' ∈ C)
      (he : coord u c % 2 = coord u c' % 2) : coord u c = coord u c' :=
    overlap_parity hR (hD (mem_filter.mp hc).1) (hD (mem_filter.mp hc').1)
      (mem_filter.mp hc).2 (mem_filter.mp hc').2 he
  by_cases hn : nearEnd L e.1
  · rw [edgeCost,if_pos hn]
    obtain ⟨b,hb⟩ := hn
    have h : C.card ≤ (range 2).card := by
      refine card_le_card_of_injOn (fun c => coord (!b) c % 2)
        (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))) ?_
      intro c hc c' hc' he
      have hf := overlap_fixed hR (hD (mem_filter.mp hc).1) (hD (mem_filter.mp hc').1)
        (mem_filter.mp hc).2 (mem_filter.mp hc').2 hb
      rw [← line_coord b c,← line_coord b c',hf,heq (!b) c hc c' hc' he]
    rw [card_range] at h
    exact Nat.mul_le_mul_right 2 h
  · rw [edgeCost,if_neg hn,mul_one]
    have h : C.card ≤ (grid 2).card := by
      refine card_le_card_of_injOn (fun c => (c.1 % 2,c.2 % 2)) ?_ ?_
      · intro c _
        exact grid_mem.mpr ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
      · intro c hc c' hc' he
        exact Prod.ext (heq true c hc c' hc' (congrArg Prod.fst he))
          (heq false c hc c' hc' (congrArg Prod.snd he))
    simpa only [grid,card_product,card_range] using h



theorem total_cell_cost {B : Box} (hR : 2*R+10 < ℓ) (hD : D ⊆ grid M)
    (hs : ∀ c ∈ D, (enlargement P R c).sites ⊆ B.sites) (S : Finset Point) :
    (∑ c ∈ D, boxCost L (enlargement P R c) S) ≤ 4 * disagreements B.sites S := by
  let E := badEdges (gridEdges B.sites) S
  let C := fun c => (enlargement P R c).sites
  have ht (c : Point) (hc : c ∈ D) :
      boxCost L (enlargement P R c) S ≤ ∑ e ∈ E, if e.1 ∈ C c then edgeCost L e else 0 := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    rintro ⟨p,q⟩ he
    exact mem_filter.mpr ⟨bad_mono (hs c hc) _ he,
      (mem_gridEdges.mp (mem_filter.mp he).1).1⟩
  apply (sum_le_sum ht).trans
  rw [sum_comm]
  have hh (e : Edge) (_ : e ∈ E) :
      (∑ c ∈ D, if e.1 ∈ C c then edgeCost L e else 0) ≤ 4 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact weighted_multiplicity hR hD P e
  simpa only [sum_const,smul_eq_mul,mul_comm,E,disagreements] using sum_le_sum hh

theorem cells_paid {B : Box} (hR : 2*R+10 < ℓ) (hD : D ⊆ grid M)
    (hs : ∀ c ∈ D, (enlargement P R c).sites ⊆ B.sites) (S : Finset Point) :
    (D.filter fun c => 4 ≤ boxCost L (enlargement P R c) S).card ≤
      disagreements B.sites S := by
  let H := D.filter fun c => 4 ≤ boxCost L (enlargement P R c) S
  have hl := sum_le_sum (s := H) (fun c hc => (mem_filter.mp hc).2)
  have hsub : H ⊆ D := filter_subset _ _
  have hs' := sum_le_sum_of_subset_of_nonneg
    (f := fun c => boxCost L (enlargement P R c) S) hsub (fun _ _ _ => Nat.zero_le _)
  have ht := hl.trans (hs'.trans (total_cell_cost hR hD hs S))
  rw [sum_const,smul_eq_mul] at ht
  change H.card ≤ _
  omega



/-- All other cells contribute disjoint patches of ones inside their own
unenlarged tiles. Duplicate witnesses therefore incur no multiplicity. -/
theorem cells_bulk {B : Box} {r : ℕ} (hℓ : 5 ≤ ℓ) (hD : D ⊆ grid M)
    (hs : ∀ c ∈ D, (enlargement P (r+5) c).sites ⊆ B.sites)
    (hh : ∀ c ∈ D, boxCost L (enlargement P (r+5) c) S < 4)
    (hw : ∀ c ∈ D, ∃ x ∈ (P.tile c).sites, ∃ p ∈ S, p ∈ grid L ∧
      Reach (fun _ => r) x p) :
    D.card * (ℓ-3)^2 ≤ (B.sites ∩ S).card := by
  let patch := fun c => (P.tile c).sites ∩ S
  have hl : 0 < ℓ := by omega
  have hgrid (c) (hc : c ∈ D) : (P.tile c).sites ⊆ grid L :=
    fun _ hp => ((P.tile_mem hl (hD hc)).mp hp).1
  have he (c) (hc : c ∈ D) : (ℓ-3)^2 ≤ (patch c).card := by
    obtain ⟨x,hx,p,hb,hp,hr⟩ := hw c hc
    exact cell_local_area hx hr hp hb (hgrid c hc) hℓ
      (fun b => (P.tile_axis hl (hD hc) b).1) (hh c hc)
  have hd : (↑D : Set Point).PairwiseDisjoint patch := by
    intro c hc c' hc' hne
    apply disjoint_left.mpr
    intro p hp hp'
    exact hne ((((P.tile_mem hl (hD hc)).mp (mem_inter.mp hp).1).2.symm).trans
      ((P.tile_mem hl (hD hc')).mp (mem_inter.mp hp').1).2)
  have hu : D.biUnion patch ⊆ B.sites ∩ S := by
    apply biUnion_subset.mpr
    intro c hc
    exact inter_subset_inter ((Box.enlarge_sub (hgrid c hc) (r+5)).trans (hs c hc))
      (Subset.refl _)
  have hcard := card_le_card hu
  rw [card_biUnion hd] at hcard
  simpa only [sum_const,smul_eq_mul] using (sum_le_sum he).trans hcard



/-- The quadratic lower bound on changes from the number of occupied
interior cells, in division-free integer form. -/
theorem cells_bound {B : Box} {r : ℕ} (hR : 2*(r+5)+10 < ℓ) (hD : D ⊆ grid M)
    (hs : ∀ c ∈ D, (enlargement P (r+5) c).sites ⊆ B.sites)
    (hw : ∀ c ∈ D, ∃ x ∈ (P.tile c).sites, ∃ p ∈ S, p ∈ grid L ∧
      Reach (fun _ => r) x p) (hz : Common B S False) :
    let u := disagreements B.sites S
    4 * (D.card * (ℓ-3)^2) ≤ 4 * (u * (ℓ-3)^2) + u^2 := by
  let H := D.filter fun c => 4 ≤ boxCost L (enlargement P (r+5) c) S
  let u := disagreements B.sites S
  have hpaid : H.card ≤ u := cells_paid hR hD hs S
  have hsub : H ⊆ D := filter_subset _ _
  have hlow (c) (hc : c ∈ D \ H) : boxCost L (enlargement P (r+5) c) S < 4 :=
    lt_of_not_ge fun h => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1,h⟩)
  have hp := cells_bulk (by omega : 5 ≤ ℓ) (sdiff_subset.trans hD)
    (fun c hc => hs c (mem_sdiff.mp hc).1) hlow (fun c hc => hw c (mem_sdiff.mp hc).1)
  have ht := (Nat.mul_le_mul_left 4 hp).trans hz.black_area
  have he : (D \ H).card + H.card = D.card := card_sdiff_add_card_eq_card hsub
  have hh := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right ((ℓ-3)^2) hpaid)
  dsimp only
  rw [← he,add_mul,mul_add]
  exact (Nat.add_le_add ht hh).trans_eq (Nat.add_comm _ _)


end

end Paper.DepthGeometry
