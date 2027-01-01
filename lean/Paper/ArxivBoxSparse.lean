import Paper.ArxivBoxShell
import Mathlib.Data.Nat.Pairing

/-!
# Sparse neighborhoods in the two-copy grid

The radii in the supplementary material determine the box and the count
used in its boundary estimate. Both spatial dimensions are clipped at the
actual ends of the grid. The proof works for any integer block size K ≥ 8.
-/
set_option autoImplicit false
namespace Paper.ArxivBox.Sparse
open Finset Real FinalLayer Paper.CoarseGrid Paper.FixedInterfaces
open scoped Classical
noncomputable section

variable {n K j : ℕ} {u v : Point} {A B S : Labels}

/-- A fixed total order of the cells, independent of the two masks. -/
def First (U : Labels) (u : Point) : Prop :=
  u ∈ U ∧ ∀ w ∈ U, Nat.pairEquiv u ≤ Nat.pairEquiv w

theorem first_exists {U : Labels} (h : U.Nonempty) : ∃ u, First U u :=
  exists_min_image U Nat.pairEquiv h

theorem First.unique {U : Labels} {w : Point} (hu : First U u) (hw : First U w) :
    u = w :=
  Nat.pairEquiv.injective (le_antisymm (hu.2 w hw.1) (hw.2 u hu.1))

/-- Choose the first occupied center, then prefer the first copy if both
occupy that cell. No use is made of the cells outside the central block. -/
theorem first_copy (h : ((A ∪ B) ∩ blockCells K v).Nonempty) :
    ∃ (u : Point) (copy : Bool), First ((A ∪ B) ∩ blockCells K v) u ∧
      copy = decide (u ∉ A) ∧ (if copy then B else A) ⊆ A ∪ B ∧ u ∈ (if copy then B else A) := by
  obtain ⟨u,hu⟩ := first_exists h
  have hAB := mem_union.mp (mem_inter.mp hu.1).1
  by_cases ha : u ∈ A
  · exact ⟨u,false,hu,by simp [ha],subset_union_left,ha⟩
  · exact ⟨u,true,hu,by simp [ha],subset_union_right,hAB.resolve_left ha⟩

private theorem axis {a z t : ℕ} (h : a ∈ Ico (t*K) ((t+1)*K)) (hj : j < K)
    (hz : a-j ≤ z ∧ z ≤ a+j) : t ≤ z/K + 1 ∧ z/K ≤ t+1 := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp h
  rw [Nat.add_mul,one_mul] at hr
  have hk : 0 < K := by omega
  have hz' : z < (z/K+1)*K := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul,one_mul] at hz'
  constructor
  · have ht : t < z/K+2 := (Nat.mul_lt_mul_right hk).mp (by rw [Nat.add_mul]; omega)
    omega
  · have ht : z/K < t+2 := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.add_mul]; omega)
    omega

theorem in_grid (hv : v ∈ grid n) (hu : u ∈ blockCells K v) :
    u ∈ grid (n*K) := by
  obtain ⟨h₁,h₂⟩ := grid_mem.mp hv
  obtain ⟨hx,hy⟩ := mem_product.mp hu
  exact grid_mem.mpr ⟨(mem_Ico.mp hx).2.trans_le (Nat.mul_le_mul_right K h₁),
    (mem_Ico.mp hy).2.trans_le (Nat.mul_le_mul_right K h₂)⟩

theorem square_subset (hv : v ∈ grid n) (hu : u ∈ blockCells K v) (hj : j < K) :
    square (n*K) u j ⊆ nhbdCells n K v := by
  intro p hp
  have hk : 0 < K := by omega
  have hm := grid_mem.mp (in_grid hv hu)
  obtain ⟨hx,hy⟩ := mem_product.mp hu
  simp only [square,mem_product,mem_Icc,le_min_iff] at hp
  have ht := axis hx hj ⟨hp.1.1,hp.1.2.1⟩
  have ht' := axis hy hj ⟨hp.2.1,hp.2.2.1⟩
  refine mem_biUnion.mpr ⟨(p.1/K,p.2/K),mem_filter.mpr
    ⟨grid_mem.mpr ⟨(Nat.div_lt_iff_lt_mul hk).mpr (by omega),
      (Nat.div_lt_iff_lt_mul hk).mpr (by omega)⟩,ht.1,ht.2,ht'.1,ht'.2⟩,?_⟩
  simp only [blockCells,mem_product,mem_Ico,← Nat.le_div_iff_mul_le hk,
    ← Nat.div_lt_iff_lt_mul hk]
  omega

private theorem sparse_count
    (hsp : ∀ w ∈ grid n, touch v w → ¬ isDenseCount K ((A ∪ B) ∩ blockCells K w).card)
    (hs : S ⊆ A ∪ B) {V : Labels} (hV : V ⊆ nhbdCells n K v) :
    100 * (S ∩ V).card ≤ 9 * K^2 := by
  let W := (grid n).filter (touch v)
  have hw : W.card ≤ 9 := by
    have h : W ⊆ patch v := fun _ ht => patch_mem.mpr (mem_filter.mp ht).2
    refine (card_le_card h).trans ?_
    rw [patch,card_product,Nat.card_Icc,Nat.card_Icc]
    exact Nat.mul_le_mul (show v.1+1+1-(v.1-1) ≤ 3 by omega)
      (show v.2+1+1-(v.2-1) ≤ 3 by omega)
  have hsub : S ∩ V ⊆ W.biUnion (fun w => (A ∪ B) ∩ blockCells K w) := by
    intro p hp
    obtain ⟨hpS,hpV⟩ := mem_inter.mp hp
    obtain ⟨w,hw',hb⟩ := mem_biUnion.mp (hV hpV)
    exact mem_biUnion.mpr ⟨w,hw',mem_inter.mpr ⟨hs hpS,hb⟩⟩
  calc
    _ ≤ 100 * ∑ w ∈ W, ((A ∪ B) ∩ blockCells K w).card :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _w ∈ W, K^2 := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun w hw' => ?_
      obtain ⟨hg,ht⟩ := mem_filter.mp hw'
      exact (lt_of_not_ge (hsp w hg ht)).le
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hw

/-- Both clipped axes have length between K/2 and 2j+1, even at a corner. -/
theorem axis_bounds {a M : ℕ} (hK : 8 ≤ K) (ha : a < M) (hm : K ≤ M)
    (hj : j ∈ Icc (startRadius K) (endRadius K)) :
    let len := min (a+j) (M-1) + 1 - (a-j)
    K ≤ 2 * len ∧ len ≤ 2*j+1 ∧ 2*j+1 ≤ 3*K := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hj
  unfold startRadius at hl
  unfold endRadius at hr
  dsimp only
  omega

/-- The empty-cell lower bound is (1/4 − 9/100)K² = 4K²/25. -/
theorem empty_lower {m k : ℕ} (harea : K^2 ≤ 4*m) (hk : 100*k ≤ 9*K^2) :
    4*K^2 ≤ 25*(m-k) ∧ k ≤ 2*(m-k) := by omega

/-- The lower bound on each side uses the real inequality 2·length ≥ K.
It also gives the area bound when the center is a corner of the grid. -/
theorem sparse_square (hK : 8 ≤ K) (hv : v ∈ grid n) (hu : u ∈ blockCells K v)
    (hsp : ∀ w ∈ grid n, touch v w → ¬ isDenseCount K ((A ∪ B) ∩ blockCells K w).card)
    (hs : S ⊆ A ∪ B) (huS : u ∈ S) :
    ∃ j, Least K (fraction (n*K) S u) j ∧
      square (n*K) u j ⊆ nhbdCells n K v ∧
      let V := square (n*K) u j
      let k := (S ∩ V).card
      K^2 ≤ 4 * V.card ∧ 1 ≤ k ∧ 100*k ≤ 9*K^2 ∧ k ≤ 2 * (V \ (S ∩ V)).card ∧
      fraction (n*K) S u j ≤ log (9 * (K : ℝ)^2) / (shells K : ℝ) := by
  have hg := in_grid hv hu
  have hend : hits (n*K) S u (endRadius K) ≤ 9 * K^2 :=
    (card_le_card (inter_subset_right.trans
      (square_subset hv hu (radii hK).2.2.1))).trans (nhbdCells_card_le n K v)
  obtain ⟨j,hj,hb⟩ := least_shell hK hg huS hend
  have hr := (mem_Icc.mp hj.1).2
  have hV := square_subset hv hu (hr.trans_lt (radii hK).2.2.1)
  have hk := sparse_count hsp hs hV
  have hn : 1 ≤ n := by have ht := (grid_mem.mp hv).1; omega
  have hm : K ≤ n*K := by simpa only [one_mul] using Nat.mul_le_mul_right K hn
  have harea : K^2 ≤ 4 * (square (n*K) u j).card := by
    simp only [square,card_product,Nat.card_Icc]
    have hp := grid_mem.mp hg
    rw [sq]
    exact (Nat.mul_le_mul (axis_bounds hK hp.1 hm hj.1).1
      (axis_bounds hK hp.2 hm hj.1).1).trans_eq (by ring)
  refine ⟨j,hj,hV,harea,hits_pos hg huS j,hk,?_,hb⟩
  rw [card_sdiff inter_subset_right]
  exact (empty_lower harea hk).2

end
end Paper.ArxivBox.Sparse
