import Paper.ArxivBoundaryMark

/-!
# Exact radii in the sparse case of the defect rectangle

SM lines 1143–1171. The inner square used to start the telescoping sum
has radius ⌈K/2⌉ − 1. Both endpoints of the test interval are included.
Only cells on artificial sides enter the numerator.
-/
set_option autoImplicit false
namespace Paper.ArxivBox.Sparse
open scoped Classical
open Finset Real FinalLayer Paper.CoarseGrid
noncomputable section

variable {K M j : ℕ} {u : Point} {S : Labels}

def startRadius (K : ℕ) := (K + 1) / 2
def endRadius (K : ℕ) := 3 * K / 4
def shells (K : ℕ) := endRadius K - startRadius K + 1

/-- The precise integer interval and its cardinality. -/
theorem radii (hK : 8 ≤ K) :
    (Icc (startRadius K) (endRadius K)).card = shells K ∧
    startRadius K - 1 + shells K = endRadius K ∧ endRadius K < K ∧ K ≤ 4 * shells K + 1 := by
  rw [Nat.card_Icc]
  unfold shells startRadius endRadius
  omega

theorem denominator (hK : 8 ≤ K) :
    0 < (K : ℝ) / 4 - 1 ∧ (K : ℝ) / 4 - 1 ≤ (shells K : ℝ) := by
  have h : (K : ℝ) ≤ 4 * (shells K : ℝ) + 1 := by
    exact_mod_cast (radii hK).2.2.2
  have hk : (8 : ℝ) ≤ K := by exact_mod_cast hK
  constructor <;> linarith

def square (M : ℕ) (u : Point) (j : ℕ) : Labels :=
  Icc (u.1 - j) (min (u.1 + j) (M - 1)) ×ˢ
  Icc (u.2 - j) (min (u.2 + j) (M - 1))

def hits (M : ℕ) (S : Labels) (u : Point) (j : ℕ) :=
  (S ∩ square M u j).card

def sides (M : ℕ) (S : Labels) (u : Point) (j : ℕ) :=
  (S ∩ artificialCells M (square M u j)).card

def fraction (M : ℕ) (S : Labels) (u : Point) (j : ℕ) : ℝ :=
  (sides M S u j : ℝ) / hits M S u j

theorem hits_pos (hu : u ∈ grid M) (hs : u ∈ S) (j : ℕ) :
    1 ≤ hits M S u j := by
  refine card_pos.mpr ⟨u,mem_inter.mpr ⟨hs,?_⟩⟩
  have h := grid_mem.mp hu
  simp only [square,mem_product,mem_Icc]
  omega

/-- Every artificial side is exactly at radius j in the maximum norm.
A missing neighbor beyond the physical edge cannot witness such a side. -/
theorem side_distance {p : Point} (hp : p ∈ artificialCells M (square M u j)) :
    max (natDist p.1 u.1) (natDist p.2 u.2) = j := by
  obtain ⟨hV,w,hw,hpw⟩ := mem_filter.mp hp
  obtain ⟨hwM,hn⟩ := mem_sdiff.mp hw
  have hM := grid_mem.mp hwM
  simp only [square,mem_product,mem_Icc,le_min_iff] at hV
  unfold natDist
  refine le_antisymm (by omega) (le_of_not_gt ?_)
  intro h
  apply hn
  simp only [square,mem_product,mem_Icc,le_min_iff]
  rcases (Paper.FixedInterfaces.strictSide_iff p w).mp hpw with
    ⟨h₁ | h₁,h₂⟩ | ⟨h₁,h₂ | h₂⟩ <;> omega

/-- Only newly added occupied cells can be on artificial sides. -/
theorem side_increment (M : ℕ) (S : Labels) (u : Point) (j : ℕ) :
    sides M S u (j+1) + hits M S u j ≤ hits M S u (j+1) := by
  have hsub : S ∩ square M u j ⊆ S ∩ square M u (j+1) := by
    refine inter_subset_inter_left ?_
    intro p hp
    simp only [square,mem_product,mem_Icc] at hp ⊢
    omega
  have hs : S ∩ artificialCells M (square M u (j+1)) ⊆
      (S ∩ square M u (j+1)) \ (S ∩ square M u j) := by
    intro p hp
    obtain ⟨hpS,ha⟩ := mem_inter.mp hp
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hpS,(mem_filter.mp ha).1⟩,fun h => ?_⟩
    have hd := side_distance ha
    have hV := (mem_inter.mp h).2
    simp only [square,mem_product,mem_Icc,le_min_iff] at hV
    unfold natDist at hd
    omega
  have h := card_le_card hs
  rw [card_sdiff hsub] at h
  have hm := card_le_card hsub
  unfold sides hits
  omega

/-- The sum bound before dividing by the exact number of radii. -/
theorem shell_sum (hu : u ∈ grid M) (hs : u ∈ S) (a m : ℕ) :
    (∑ i ∈ range m, fraction M S u (a+i+1)) ≤
      log (hits M S u (a+m) : ℝ) - log (hits M S u a : ℝ) := by
  let k (i : ℕ) := (hits M S u (a+i) : ℝ)
  have hk (i : ℕ) : 0 < k i := by
    have hp : 0 < hits M S u (a+i) := hits_pos hu hs _
    unfold k
    exact_mod_cast hp
  have hstep (i : ℕ) (_ : i ∈ range m) :
      fraction M S u (a+i+1) ≤ log (k (i+1)) - log (k i) := by
    have hb : (sides M S u (a+i+1) : ℝ) + k i ≤ k (i+1) := by
      simp only [k,← Nat.add_assoc]
      exact_mod_cast side_increment M S u (a+i)
    have hl := log_le_sub_one_of_pos (div_pos (hk i) (hk (i+1)))
    rw [log_div (hk i).ne' (hk (i+1)).ne'] at hl
    have h := div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr hb) (hk (i+1)).le
    rw [sub_div,div_self (hk (i+1)).ne'] at h
    change (sides M S u (a+i+1) : ℝ) / k (i+1) ≤ _
    linarith only [hl,h]
  have h := sum_le_sum hstep
  rw [sum_range_sub (fun i => log (k i))] at h
  exact h

/-- Ties in the minimum are resolved in favor of the smaller radius. -/
def Least (K : ℕ) (f : ℕ → ℝ) (j : ℕ) : Prop :=
  j ∈ Icc (startRadius K) (endRadius K) ∧
    ∀ r ∈ Icc (startRadius K) (endRadius K), f j ≤ f r ∧ (f j = f r → j ≤ r)

theorem Least.unique {f : ℕ → ℝ} {i : ℕ} (hi : Least K f i) (hj : Least K f j) :
    i = j := by
  have h₁ := hi.2 j hj.1
  have h₂ := hj.2 i hi.1
  have he := le_antisymm h₁.1 h₂.1
  exact le_antisymm (h₁.2 he) (h₂.2 he.symm)

private theorem exists_least (hK : 8 ≤ K) (f : ℕ → ℝ) : ∃ j, Least K f j := by
  let I := Icc (startRadius K) (endRadius K)
  have hI : I.Nonempty :=
    ⟨startRadius K,mem_Icc.mpr ⟨le_rfl,by unfold startRadius endRadius; omega⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image I f hI
  let T := I.filter (fun r => f i = f r)
  have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hj,he⟩ := mem_filter.mp (min'_mem T ht)
  refine ⟨T.min' ht,hj,fun r hr => ⟨he.symm.trans_le (hmin r hr),?_⟩⟩
  intro h
  exact min'_le T r (mem_filter.mpr ⟨hr,he.trans h⟩)

theorem least_shell (hK : 8 ≤ K) (hu : u ∈ grid M) (hs : u ∈ S)
    (hend : hits M S u (endRadius K) ≤ 9 * K^2) :
    ∃ j, Least K (fraction M S u) j ∧
      fraction M S u j ≤ log (9 * (K : ℝ)^2) / (shells K : ℝ) := by
  obtain ⟨j,hj⟩ := exists_least hK (fraction M S u)
  have hp := denominator hK
  refine ⟨j,hj,(le_div_iff₀ (hp.1.trans_le hp.2)).mpr ?_⟩
  let a := startRadius K - 1
  have hsum := shell_sum hu hs a (shells K)
  rw [show a + shells K = endRadius K from (radii hK).2.1] at hsum
  have hmin (i : ℕ) (hi : i ∈ range (shells K)) :
      fraction M S u j ≤ fraction M S u (a+i+1) := by
    refine (hj.2 (a+i+1) (mem_Icc.mpr ?_)).1
    have hi' := mem_range.mp hi
    unfold shells startRadius endRadius at hi'
    unfold a startRadius endRadius
    omega
  have hlo := sum_le_sum hmin
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at hlo
  have ha : (1 : ℝ) ≤ hits M S u a := by exact_mod_cast hits_pos hu hs a
  have he : (1 : ℝ) ≤ hits M S u (endRadius K) := by exact_mod_cast hits_pos hu hs (endRadius K)
  exact (hlo.trans hsum).trans ((sub_le_self _ (log_nonneg ha)).trans
    (log_le_log (zero_lt_one.trans_le he) (by exact_mod_cast hend)))

end
end Paper.ArxivBox.Sparse
