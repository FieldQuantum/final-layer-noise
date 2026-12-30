import Paper.CycleCircuitHoleDefs
import Paper.SlidingCostDefs
import Paper.ColumnPair

/-!
# S3 and Methods, unread blocks for the square lattice

This is the physical statement, including the small lattice convention
and either axis of unread blocks. The bound applies to absolute conditional
covariances and to changes in the conditional probability of outcome one.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CoarseGrid
noncomputable section

variable {L d : ℕ}

/-- The number of coarse rows or columns, with one block on small lattices. -/
def coarseCount (L d : ℕ) := max 1 (N_of_Ld L d)

def coarseBlock (L d : ℕ) (x : Site L) : Point :=
  if 2 ≤ N_of_Ld L d then blockOf L d x else (0,0)

theorem coarseBlock_in_grid (hd : 1 ≤ d) (x : Site L) :
    coarseBlock L d x ∈ grid (coarseCount L d) := by
  unfold coarseCount coarseBlock
  split_ifs with h
  · rw [max_eq_right (by omega : 1 ≤ N_of_Ld L d)]
    exact blockOf_in_grid hd (by omega) x
  · rw [max_eq_left (by omega : N_of_Ld L d ≤ 1)]
    exact grid_mem.mpr ⟨by decide, by decide⟩

def unread (loc : Site L → Point) (S : Finset (Site L)) (P : Labels) : Prop :=
  ∀ v ∈ P, Disjoint (univ.filter (fun x => loc x = v)) S

theorem unread_iff (loc : Site L → Point) (S : Finset (Site L)) (P : Labels) :
    unread loc S P ↔ ∀ x ∈ S, loc x ∉ P := by
  constructor
  · intro h x hx hp
    exact disjoint_left.mp (h (loc x) hp) (mem_filter.mpr ⟨mem_univ _,rfl⟩) hx
  · intro h v hv
    exact disjoint_left.mpr fun x hx hs => h x hs ((mem_filter.mp hx).2.symm ▸ hv)

/-- The factor common to the bit and spin versions. -/
def holeFactor (N R m : ℕ) : ℝ := exp 1 * ((N:ℝ)^2 * exp (-(R:ℝ)) + exp (-(m:ℝ)))

/-- Both formulae use one depth threshold, independent of lattice size,
endpoints, conditioning set, unread blocks and measurement bases. -/
theorem special_hole :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ (L : ℕ) (W : Site L → Gate Qubit)
      (F : Finset (Site L)) (i j : Site L) (P : Labels),
    i ≠ j → i ∉ F → j ∉ F → P ⊆ grid (coarseCount L d) →
    unread (coarseBlock L d) (insert i (insert j F)) P → separate P →
    let R := blockGap (coarseBlock L d i) (coarseBlock L d j)
    let H := holeFactor (coarseCount L d) R P.card
    specialCov standard L d W F i j ≤ 16 * H ∧
    specialDelta standard L d W F i j ≤ 8 * H := by
  obtain ⟨d₁,hd₁,hr⟩ := LocalEstimateConcrete.concrete_two_point_estimate
  obtain ⟨d₂,hd₂,hc⟩ := ColumnPair.concrete_two_point_estimate
  refine ⟨max d₁ d₂, by omega, ?_⟩
  intro d hd L W F i j P hij hi hj hp hu hs R H
  have hL := size_of_endpoints hij
  have hd4 : 4 ≤ d := by omega
  have hspin : specialCov standard L d W F i j ≤ 16 * H := by
    by_cases hN : 2 ≤ N_of_Ld L d
    · have hN₁ : 1 ≤ N_of_Ld L d := by omega
      rw [(specialCov_transfer standard_cyclic hL hd4 W hj i).2,
        standard_meanResidual, SlidingCost.meanResidual_singleton_eq_pairMean hij hi hj]
      let S := insert i (insert j F)
      let a : ↥S := ⟨i,mem_insert_self _ _⟩
      let b : ↥S := ⟨j,mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [unread_iff] at hu
      simp only [H, R, holeFactor, coarseBlock, if_pos hN, coarseCount,
        max_eq_right hN₁] at hu hp ⊢
      have hpun : ∀ x : ↥S, blockOf L d x.val ∉ P := fun x => hu x.val x.property
      have hspan := blockGap_span (blockOf L d a.val) (blockOf L d b.val)
      rcases hs with hs | hs
      · simpa only [neg_one_mul, mul_assoc] using
          (hr d (by omega) L _ hN₁ S a b P hp hpun hs hspan).2
      · simpa only [neg_one_mul, mul_assoc] using
          hc d (by omega) L _ hN₁ S a b P hp hpun hs hspan
    · refine (specialCov_le_one standard_cyclic hL hd4 W hj i).trans ?_
      have hN₁ : N_of_Ld L d ≤ 1 := by omega
      simp only [H, R, holeFactor, coarseCount, max_eq_left hN₁, coarseBlock,
        if_neg hN, blockGap, natDist, Nat.sub_self, Nat.add_zero, max_self,
        Nat.cast_zero, Nat.cast_one, neg_zero, exp_zero, one_pow, one_mul]
      have h1 : 1 ≤ exp 1 := one_le_exp_iff.mpr (by norm_num)
      have h2 : 1 ≤ 1 + exp (-(P.card:ℝ)) := le_add_of_nonneg_right (exp_pos _).le
      exact one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_mul_of_one_le_of_one_le h1 h2)
  exact ⟨hspin, by rw [specialCov_eq_delta] at hspin; linarith⟩

end
end Paper.CycleCircuit
