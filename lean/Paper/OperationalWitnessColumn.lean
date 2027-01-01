import Paper.OperationalWitnessCovariance
import Paper.DepthProofThreshold

/-!
# A strictly positive instance of the S11 exponential covariance bound

Use opposite ends of a physical column and observe the entire first
group column except the endpoints. The second group column is unread.
The intervening physical path gives strict positivity in every fixed
product basis under the same measure as the upper bound.
-/

set_option autoImplicit false

namespace Paper.OperationalWitness
open FinalLayer Finset Real Paper.Circuit Paper.ShellTransfer
open Paper.CycleCircuit Paper.GroupOrder Paper.DepthProof
open Paper.DepthGeometry (Cyclic)
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {d L : ℕ}

/-- No auxiliary geometry, record or witness circuit is assumed. -/
theorem column (hσ : Cyclic σ) (hd : 550 ≤ d)
    (hL : 3*cells d*(ell d+1)*(ell d+1) ≤ L) :
    ∃ (i j : Site L) (F : Finset (Site L)),
      gridDist i j = L-1 ∧ i ≠ j ∧ i ∉ F ∧ j ∉ F ∧ F.Nonempty ∧
      (∀ W, 0 < specialCov σ L d W F i j ∧
        specialCov σ L d W F i j ≤ exp (-(groups L d:ℝ)/2)) ∧
      exp (-(groups L d:ℝ)/2) < 1 := by
  have hn := enough_blocks hd hL
  unfold blocks at hn
  have hg : 80 ≤ groups L d := by have := ell_lower hd; omega
  obtain ⟨T,_,hp⟩ := exists_pairEstimate σ hd hL (shellInput hσ hd L hL)
  let P := asPartition hd T
  have hsize : 80 ≤ L := hg.trans (grid_bounds P).1
  have hstart (b : Bool) : P.loc b 0 = 0 := by
    obtain ⟨hz,hl,_⟩ := P.locate b 0 (by omega)
    have h := (P.gap b (Nat.zero_le _) hz.le).1
    omega
  have hend : P.loc true (L-1) = groups L d - 1 := by
    obtain ⟨hz,_,hu⟩ := P.locate true (L-1) (by omega)
    have h := (P.gap true (show P.loc true (L-1)+1 ≤ groups L d from hz) le_rfl).1
    rw [P.finish] at h
    omega
  let f : ℕ → Site L := fun k => (⟨min k (L-1),by omega⟩,⟨0,by omega⟩)
  let i := f 0
  let j := f (L-1)
  let F := firstExcept P i j
  have hf (k : ℕ) (hk : k ≤ L-1) : (f k).1.val = k := min_eq_left hk
  have hdist : gridDist i j = L-1 := by simp [gridDist,i,j,f]
  have hij : i ≠ j := by intro he; rw [he,gridDist_self] at hdist; omega
  have hi : i ∉ F := by simp [F,firstExcept]
  have hj : j ∉ F := by simp [F,firstExcept]
  have hcol (k : ℕ) : (blockOf P (f k)).2 = 0 := hstart false
  have hgap : blockGap (blockOf P i) (blockOf P j) = groups L d - 1 := by
    simp [i,j,f,blockOf,hstart,hend,blockGap,Paper.CoarseGrid.natDist]
  have hm (k : ℕ) (hk : k ≤ L-1) (hk₀ : 0 < k) (hk₁ : k < L-1) : f k ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,hcol k,?_,?_⟩
    · intro he
      have h := congrArg (fun x : Site L => x.1.val) he
      change (f k).1.val = (f 0).1.val at h
      rw [hf _ hk,hf _ (by omega)] at h
      omega
    · intro he
      have h := congrArg (fun x : Site L => x.1.val) he
      change (f k).1.val = (f (L-1)).1.val at h
      rw [hf _ hk,hf _ le_rfl] at h
      omega
  have hpath (k : ℕ) (hk : k < L-1) : (f k,f (k+1)) ∈ edges σ L d := by
    have hrow : (f k).1.val+1 = (f (k+1)).1.val := by rw [hf _ hk.le,hf _ hk]
    rcases Nat.mod_two_eq_zero_or_one (f k).1.val with hv|hv
    · exact matching_subset hσ (by omega) 2 (mem_vertMatching.mpr ⟨rfl,hv,hrow⟩)
    · exact matching_subset hσ (by omega) 3 (mem_vertMatching.mpr ⟨rfl,hv,hrow⟩)
  refine ⟨i,j,F,hdist,hij,hi,hj,⟨f 1,hm 1 (by omega) (by omega) (by omega)⟩,?_,?_⟩
  · intro W
    constructor
    · refine Path.positive_path hσ (by omega) (by omega) F f (L-1) hij hi hj ?_ ?_ hpath W
      · intro a b ha hb hab
        exact (hf _ ha.le).symm.trans ((congrArg (fun x : Site L => x.1.val) hab).trans
          (hf _ hb.le))
      · intro k hk
        by_cases h₀ : k = 0
        · rw [h₀]; exact mem_insert_self _ _
        by_cases h₁ : k = L-1
        · rw [h₁]; exact mem_insert_of_mem (mem_insert_self _ _)
        exact mem_insert_of_mem (mem_insert_of_mem (hm k hk (by omega) (by omega)))
    · obtain ⟨_,_,_,_,_,_,_,_,hA,_,hs,hc,_⟩ := column_test P hg
      have hu : unread (blockOf P) (insert i (insert j F)) (secondColumn (groups L d)) := by
        apply (unread_iff _ _ _).mpr
        intro x hx hbad
        have hz : (blockOf P x).2 = 0 := by
          rcases mem_insert.mp hx with rfl | hx
          · exact hcol 0
          rcases mem_insert.mp hx with rfl | hx
          · exact hcol (L-1)
          exact (mem_filter.mp hx).2.1
        exact zero_ne_one (hz.symm.trans (mem_singleton.mp (mem_product.mp hbad).2))
      apply (special_hole_grouped hσ (by omega) hp W F i j _ hij hi hj hA hu hs).1.trans
      change 144 * holeFactor _ (blockGap (blockOf P i) (blockOf P j)) _ ≤ _
      rw [hgap,hc]
      exact hole_decay hg
  · have hx : (80:ℝ) ≤ groups L d := by exact_mod_cast hg
    exact exp_lt_one_iff.mpr (by linarith)

end
end Paper.OperationalWitness
