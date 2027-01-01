import Paper.EmpiricalPatchSplit
import Paper.EmpiricalWeakSingleton

/-!
# SM S9. The retained XEB kernel with one omitted row

For each middle string, arrange the ideal marginal as a matrix whose
rows are last-row assignments and whose columns are first-row assignments.
Row sums, column sums and the matrix sum suffice to evaluate the proposal
and its expected linear score.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch.Split

open Finset Paper.Sampler Paper.ObservableMean
open Paper.Empirical.Calibration
open Paper.Circuit (Site)
noncomputable section

variable {A C : Type} [Fintype A] [Fintype C]

def row (m : C → A → ℝ) (j : C) := ∑ i, m j i

def col (m : C → A → ℝ) (i : A) := ∑ j, m j i

def mass (m : C → A → ℝ) := ∑ j, row m j

def cell (m : C → A → ℝ) (j : C) (i : A) :=
  col m i * (row m j / if 0 < mass m then mass m else 1)

def kernel (m : C → A → ℝ) :=
  if mass m = 0 then 0 else
    (∑ j, row m j * ∑ i, col m i * m j i) / mass m

theorem kernel_spec (m : C → A → ℝ) (hm : ∀ j i, 0 ≤ m j i) :
    (∑ j, ∑ i, cell m j i * m j i) = kernel m := by
  have hr (j : C) : 0 ≤ row m j := sum_nonneg fun i _ => hm j i
  have ht : 0 ≤ mass m := sum_nonneg fun j _ => hr j
  rw [kernel]
  split_ifs with h
  · have hz (j : C) : row m j = 0 := (sum_eq_zero_iff_of_nonneg (fun i _ => hr i)).mp h j
      (mem_univ _)
    simp only [cell,hz,zero_div,mul_zero,zero_mul,sum_const_zero]
  · have hp : 0 < mass m := ht.lt_of_ne (Ne.symm h)
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [cell,if_pos hp]
    ring

variable {X : Type} [DecidableEq X] [Fintype X] {T F G : Finset X} {L : ℕ}

def table (P : (X → Bool) → ℝ) (h : F ∪ G = T) (b : Bits (F ∩ G))
    (j : Bits (G \ F)) (i : Bits (F \ G)) :=
  marginalDist P T (layout h (b,j,i))

theorem front_sum (P : (X → Bool) → ℝ) (h : F ∪ G = T) (v : Parts F G) :
    marginalOn P F (pad T (layout h v)) = col (table P h v.1) v.2.2 := by
  have hs : F ⊆ T := h ▸ subset_union_left
  rw [marginal_cut P hs,← Equiv.sum_comp (layout h)]
  simp [front,Fintype.sum_prod_type,ite_and,table,col]

theorem back_sum (P : (X → Bool) → ℝ) (h : F ∪ G = T) (v : Parts F G) :
    marginalOn P G (pad T (layout h v)) = row (table P h v.1) v.2.1 := by
  have hs : G ⊆ T := h ▸ subset_union_right
  rw [marginal_cut P hs,← Equiv.sum_comp (layout h)]
  simp [back,Fintype.sum_prod_type,ite_and,table,row]
  rw [sum_eq_single v.2.1]
  · simp
  · exact fun j _ hj => sum_eq_zero fun i _ => if_neg hj
  · exact fun h => (h (mem_univ _)).elim

theorem middle_sum (P : (X → Bool) → ℝ) (h : F ∪ G = T) (v : Parts F G) :
    marginalOn P (F ∩ G) (pad T (layout h v)) = mass (table P h v.1) := by
  have hs : F ∩ G ⊆ T := h ▸ inter_subset_left.trans subset_union_left
  rw [marginal_cut P hs,← Equiv.sum_comp (layout h)]
  simp [middle,Fintype.sum_prod_type,table,row,mass]
  rw [sum_eq_single v.1]
  · simp
  · exact fun b _ hb => sum_eq_zero fun j _ => sum_eq_zero fun i _ => if_neg hb
  · exact fun h => (h (mem_univ _)).elim

theorem block_cell (P : (X → Bool) → ℝ) (h : F ∪ G = T) (v : Parts F G) :
    blockLaw P F G (pad T (layout h v)) = cell (table P h v.1) v.2.1 v.2.2 := by
  dsimp only [blockLaw,cell]
  rw [front_sum,back_sum,middle_sum]

theorem block_kernel {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (h : F ∪ G = T) :
    score T.card (marginalDist P T) (fun z => blockLaw P F G (pad T z)) =
      2^T.card * (∑ b, kernel (table P h b)) - 1 := by
  rw [score,mean,← Equiv.sum_comp (layout h),Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,block_cell]
  refine congrArg (fun y : ℝ => 2^T.card * y - 1) (sum_congr rfl fun b _ => ?_)
  exact kernel_spec (table P h b) (fun _ _ => marginalOn_nonneg hp _ _)

def early (e : X ↪ Site L) (T : Finset X) (r w : ℕ) :=
  T.filter fun i => (e i).1.val ≤ r+w

def late (e : X ↪ Site L) (T : Finset X) (r : ℕ) :=
  T.filter fun i => r < (e i).1.val

omit [Fintype X] in
theorem cover (e : X ↪ Site L) (T : Finset X) (r w : ℕ) :
    early e T r w ∪ late e T r = T := by
  ext i
  simp only [early,late,mem_union,mem_filter]
  by_cases hi : i ∈ T <;> simp [hi]
  omega

theorem proposal_kernel {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (T : Finset X) (r w : ℕ)
    (hRows : ∀ i ∈ T, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) :
    score T.card (marginalDist P T) (proposal P e T w) =
      2^T.card * (∑ b, kernel (table P (cover e T r w) b)) - 1 := by
  rw [funext (proposal_block hp hs e T r w hRows)]
  exact block_kernel hp (cover e T r w)

theorem full_kernel {P : (X → Bool) → ℝ} (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (T : Finset X) (w : ℕ)
    (h : ∀ i ∈ T, ∀ j ∈ T, (e i).1.val ≤ (e j).1.val+w) :
    score T.card (marginalDist P T) (proposal P e T w) =
      2^T.card * (∑ z, marginalDist P T z ^ 2) - 1 := by
  rw [no_omission hp hs e T w h,score,mean]
  simp only [sq]

end
end Paper.Empirical.Patch.Split
