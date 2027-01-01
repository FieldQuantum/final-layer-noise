import Paper.DepthGeometryShell

/-!
# A period of aligned slices pays for all assigned shells
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


variable {ι : Type*} {A : Finset ι} {B : Box} {S : Finset Point}
  {W : ι → Wall} {m : Fin 4} {R : ι → Box} {U : ℕ}

/-- Keep the orientation in the representation of a line. -/
def mixedLines (V S : Finset Point) : Finset (Bool × ℕ) :=
  {true} ×ˢ mixed V S true ∪ {false} ×ˢ mixed V S false

theorem mem_mixedLines {V S : Finset Point} {b : Bool} {i : ℕ} :
    (b,i) ∈ mixedLines V S ↔ i ∈ mixed V S b := by
  cases b <;> simp [mixedLines]

theorem mixedLines_le (V S : Finset Point) :
    (mixedLines V S).card ≤ disagreements V S := by
  apply (card_union_le _ _).trans
  simp only [card_product,card_singleton,one_mul]
  exact mixed_sum V S true

/-- Lines through the square that are locally monochromatic and have
distinct normal coordinates. -/
def cleanLines (R : Box) (S : Finset Point) (n : Bool) : Finset (Bool × ℕ) :=
  {n} ×ˢ (R.axis n \ mixed R.sites S n)

theorem HitSquare.deficient {R : Box} {w : Wall} (h : HitSquare R S w m)
    (hsub : R.sites ⊆ B.sites) (hz : Common B S False)
    (hd : disagreements R.sites S < w.demand m) :
    96 ≤ (cleanLines R S w.normal).card ∧
    cleanLines R S w.normal ⊆ mixedLines B.sites S := by
  have hone := h.local_one hd
  constructor
  · rw [cleanLines,card_product,card_singleton,one_mul]
    have hm := (mixed_le_total R.sites S w.normal).trans_lt (hd.trans_le (w.demand_le m))
    have hsize := h.wide w.normal
    have hdiff : (R.axis w.normal).card ≤
        (R.axis w.normal \ mixed R.sites S w.normal).card + (mixed R.sites S w.normal).card :=
      card_le_card_sdiff_add_card
    omega
  · rintro ⟨b,i⟩ hi
    obtain ⟨hb,hi,hclean⟩ := (mem_product.mp hi).imp_right mem_sdiff.mp
    obtain rfl := mem_singleton.mp hb
    obtain ⟨j,hj⟩ := card_pos.mp ((by decide : 0 < 100).trans_le (h.wide (!w.normal)))
    have hp := Box.mem_line.mpr ⟨hi,hj⟩
    have hl : coord w.normal (atLine w.normal i j) ∉ mixed R.sites S w.normal := by
      simpa only [coord_line] using hclean
    have hmem := (hone _ hp w.normal hl).mpr trivial
    apply mem_mixedLines.mpr
    simpa only [coord_line] using hz.mixed_of_opposite (hsub hp) (fun he => he.mp hmem) w.normal

/-- Geometry of all witness squares on the same slice. Only the choice of
wall and endpoint in `W` needs to persist across slices. -/
structure SquareFamily (B : Box) (S : Finset Point) (m : Fin 4)
    (A : Finset ι) (W : ι → Wall) (R : ι → Box) : Prop where
  inside : ∀ i ∈ A, (R i).sites ⊆ B.sites
  hit : ∀ i ∈ A, HitSquare (R i) S (W i) m
  separate : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (R i).sites (R j).sites
  project : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (W i).normal = (W j).normal →
    Disjoint ((R i).axis (W i).normal) ((R j).axis (W j).normal)



/-- A square with too few changes uses at least 96 distinct global mixed lines. -/
theorem SquareFamily.few_deficient (h : SquareFamily B S m A W R) (hz : Common B S False) :
    96 * (A.filter fun i => disagreements (R i).sites S < (W i).demand m).card ≤
      disagreements B.sites S := by
  let D := A.filter fun i => disagreements (R i).sites S < (W i).demand m
  let T := fun i => cleanLines (R i) S (W i).normal
  have hs : D ⊆ A := filter_subset _ _
  have hp : (↑D : Set ι).PairwiseDisjoint T := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    rintro ⟨b,k⟩ hk hk'
    obtain ⟨hb,hi'⟩ := mem_product.mp hk
    obtain ⟨hb',hj'⟩ := mem_product.mp hk'
    have he := (mem_singleton.mp hb).symm.trans (mem_singleton.mp hb')
    exact disjoint_left.mp (h.project i (hs hi) j (hs hj) hne he)
      (mem_sdiff.mp hi').1 (mem_sdiff.mp hj').1
  have ht (i) (hi : i ∈ D) : 96 ≤ (T i).card ∧ T i ⊆ mixedLines B.sites S :=
    (h.hit i (hs hi)).deficient (h.inside i (hs hi)) hz (mem_filter.mp hi).2
  have hsub : D.biUnion T ⊆ mixedLines B.sites S :=
    biUnion_subset.mpr fun i hi => (ht i hi).2
  have hu := (card_le_card hsub).trans (mixedLines_le _ _)
  rw [card_biUnion hp] at hu
  have hl := (sum_le_sum (fun i hi => (ht i hi).1)).trans hu
  simpa only [sum_const,smul_eq_mul,mul_comm,D] using hl



theorem SquareFamily.local_cost (h : SquareFamily B S m A W R) :
    (∑ i ∈ A, disagreements (R i).sites S) ≤ disagreements B.sites S := by
  let E := fun i => badEdges (gridEdges (R i).sites) S
  have hp : (↑A : Set ι).PairwiseDisjoint E := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    rintro ⟨p,q⟩ he he'
    exact disjoint_left.mp (h.separate i hi j hj hne)
      (mem_gridEdges.mp (mem_filter.mp he).1).1
      (mem_gridEdges.mp (mem_filter.mp he').1).1
  have hs : A.biUnion E ⊆ badEdges (gridEdges B.sites) S :=
    biUnion_subset.mpr fun i hi => bad_mono (h.inside i hi) _
  have ht := card_le_card hs
  rw [card_biUnion hp] at ht
  exact ht

theorem SquareFamily.cost (h : SquareFamily B S m A W R)
    (hm : Miss B S U) (hu : ∀ b, U ≤ (B.axis b).card)
    (hA : 5 * A.card ≤ U) :
    96 * (∑ i ∈ A, (W i).demand m) ≤ 101 * disagreements B.sites S := by
  by_cases ht : disagreements B.sites S < U
  · have hd := h.few_deficient (hm.common_zero hu ht)
    have hl := h.local_cost
    have hw : ∀ i ∈ A, (W i).demand m ≤ disagreements (R i).sites S +
        if disagreements (R i).sites S < (W i).demand m then 5 else 0 := by
      intro i _
      have h₁ := (W i).demand_le m
      split <;> omega
    have hs := sum_le_sum hw
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hs
    omega
  · have hs := sum_le_sum (s := A) (fun i _ => (W i).demand_le m)
    rw [sum_const,smul_eq_mul] at hs
    omega



/-- Exact period bound, before rounding down the coefficient to 3.79. -/
theorem shell_period_exact {σ : ℕ → Fin 4} {slice : ℕ → Finset Point} {t : ℕ}
    (hσ : Cyclic σ) (hu : ∀ b, U ≤ (B.axis b).card) (hA : 5 * A.card ≤ U)
    (hs : ∀ j, t ≤ j → j < t+4 →
      Miss B (slice j) U ∧ ∃ R, SquareFamily B (slice j) (σ j) A W R) :
    1536 * A.card ≤ 101 * ∑ i ∈ range 4, disagreements B.sites (slice (t+i)) := by
  obtain ⟨π,hπ⟩ := hσ t
  have hcost (i : Fin 4) :
      96 * (∑ k ∈ A, (W k).demand (π i)) ≤
      101 * disagreements B.sites (slice (t+i.val)) := by
    obtain ⟨hm,R,h⟩ := hs (t+i.val) (by omega) (by omega)
    rw [← hπ i]
    exact h.cost hm hu hA
  have hsum := sum_le_sum (s := univ) (fun i _ => hcost i)
  rw [← mul_sum,← mul_sum,sum_comm,
    Fin.sum_univ_eq_sum_range (fun i => disagreements B.sites (slice (t+i))) 4] at hsum
  simp only [Wall.demand_cycle, sum_const, smul_eq_mul] at hsum
  omega

/-- SM (depth-period), for an arbitrary start in an arbitrary cyclic order. -/
theorem shell_period {σ : ℕ → Fin 4} {slice : ℕ → Finset Point} {t : ℕ}
    (hσ : Cyclic σ) (hu : ∀ b, U ≤ (B.axis b).card) (hA : 5 * A.card ≤ U)
    (hs : ∀ j, t ≤ j → j < t+4 →
      Miss B (slice j) U ∧ ∃ R, SquareFamily B (slice j) (σ j) A W R) :
    4 * (379/100 : ℝ) * A.card ≤
      ∑ i ∈ range 4, (disagreements B.sites (slice (t+i)) : ℝ) := by
  have hh := shell_period_exact hσ hu hA hs
  have hh' : 1536 * (A.card : ℝ) ≤
      101 * ∑ i ∈ range 4, (disagreements B.sites (slice (t+i)) : ℝ) := by
    exact_mod_cast hh
  linarith [Nat.cast_nonneg (α := ℝ) A.card]


end

end Paper.DepthGeometry
