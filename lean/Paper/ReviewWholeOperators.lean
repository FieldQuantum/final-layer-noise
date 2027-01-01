import Paper.ShellJointWalsh
import Paper.CycleCircuitWalshPhysical

/-!
# SM S3, pointwise Walsh multiplier identities

All identities precede the norm. A block miss is the product of its
cell misses. Tensor factors for additional misses are idempotent even
when they overlap other prescribed projections.
-/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset Real FinalLayer
open Paper.Circuit Paper.CoarseGrid Paper.CycleCircuit.Exposed
open Paper.ShellJoint (flag neighbors mem_neighbors)
open Paper.ShellJoint.Walsh (D tensor_miss)
open Paper.CycleCircuit.WalshCost (defectWeight sideWeight)
open scoped Classical
noncomputable section

theorem inclusion {X : Type*} [DecidableEq X] (S : Finset X) (E : X → ℝ) :
    1 - ∏ u ∈ S, (1 - E u) =
      ∑ T ∈ S.powerset.erase ∅, (-1:ℝ)^(T.card+1) * ∏ u ∈ T, E u := by
  rw [prod_sub (fun _ => (1:ℝ)) E S]
  simp only [prod_const_one,mul_one]
  rw [← sum_erase_add _ _ (show ∅ ∈ S.powerset from mem_powerset.mpr (empty_subset _))]
  simp only [card_empty,pow_zero,prod_empty,mul_one]
  have he (T : Finset X) :
      (-1:ℝ)^(T.card+1) * ∏ u ∈ T, E u = -((-1:ℝ)^T.card * ∏ u ∈ T, E u) := by
    rw [pow_succ]
    ring
  simp_rw [he,sum_neg_distrib]
  ring

theorem alternating (k : ℕ) (hk : 0 < k) :
    (∑ j ∈ (range (k+1)).erase 0, (-1:ℝ)^(j+1) * k.choose j) = 1 := by
  have h := add_pow (-1:ℝ) 1 k
  rw [←sum_erase_add _ _ (mem_range.mpr (Nat.succ_pos k))] at h
  simp only [neg_add_cancel,zero_pow hk.ne',one_pow,mul_one,pow_zero,Nat.choose_zero_right,
    Nat.cast_one] at h
  have he (j : ℕ) : (-1:ℝ)^(j+1) * k.choose j = -((-1:ℝ)^j * k.choose j) := by
    rw [pow_succ]
    ring
  simp_rw [he,sum_neg_distrib]
  linarith

variable {L d : ℕ} {M : Finset (Site L)}

def cell (M : Finset (Site L)) (d : ℕ) (p : Point) : Finset ↥M :=
  univ.filter fun x => cellOf L d x.1 = p

theorem block_average (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (v : Point) (S : Finset ↥M) :
    D (region M d v) S = ∏ p ∈ blockCells (K_of_d d) v, D (cell M d p) S := by
  have he (p : Point) : Disjoint (cell M d p) S ↔ p ∉ pattern d S := by
    rw [pattern,mem_image]
    constructor
    · rintro h ⟨x,hx,hp⟩
      exact disjoint_left.mp h (mem_filter.mpr ⟨mem_univ _,hp⟩) hx
    · exact fun h => disjoint_left.mpr fun x hx hx' => h ⟨x,hx',(mem_filter.mp hx).2⟩
  unfold D
  simp_rw [he]
  rw [← ShellJoint.flag_all,←not_mem_active,←pattern_hits hd hN]
  congr 1
  exact propext ⟨fun h p hp hp' => h ⟨p,mem_inter.mpr ⟨hp',hp⟩⟩,
    fun h ⟨p,hp⟩ => h p (mem_inter.mp hp).2 (mem_inter.mp hp).1⟩

theorem sigma (d : ℕ) (v u : Point) (S : Finset ↥M) :
    (1-D (region M d v) S) * D (region M d u) S = sideWeight d M v u S := by
  unfold D sideWeight
  rw [← not_mem_active,← not_mem_active]
  by_cases h : v ∈ active d S <;> simp [flag,h]

def emptyPair (d : ℕ) (M : Finset (Site L)) (p : SupportPair ↥M) (v : Point) :=
  D (region M d v) p.1 * D (region M d v) p.2

theorem defect (d : ℕ) (v : Point) (p : SupportPair ↥M) :
    defectWeight d M v p =
      (1 - emptyPair d M p v) * (1 - ∏ u ∈ neighbors (N_of_Ld L d) v, (1-emptyPair d M p u)) := by
  have he (u : Point) : 1 - emptyPair d M p u = flag (u ∈ active d (occupied p)) := by
    rw [emptyPair,tensor_miss,D,← not_mem_active]
    by_cases h : u ∈ active d (occupied p) <;> simp [flag,h]
  simp_rw [he]
  rw [← ShellJoint.flag_all]
  have hh : v ∈ defects d (occupied p) ↔ v ∈ active d (occupied p) ∧
      ¬∀ u ∈ neighbors (N_of_Ld L d) v, u ∈ active d (occupied p) := by
    rw [defects,mem_filter]
    push_neg
    constructor
    · rintro ⟨h,u,hu,hs,hn⟩
      exact ⟨h,u,mem_neighbors.mpr ⟨hu,fun h' => hn (h'.symm ▸ h),hs⟩,hn⟩
    · rintro ⟨h,u,hu,hn⟩
      exact ⟨h,u,(mem_neighbors.mp hu).1,(mem_neighbors.mp hu).2.2,hn⟩
  rw [defectWeight,hh]
  have hflag (A B : Prop) : flag (A ∧ ¬B) = flag A * (1 - flag B) := by
    by_cases ha : A <;> by_cases hb : B <;> simp [flag,ha,hb]
  exact hflag _ _

/-- The chosen empty neighbor can be projected a second time.
The first summand includes a double hit. -/
theorem split (d : ℕ) (v : Point) {Z : Finset Point} {u : Point} (hu : u ∈ Z)
    (p : SupportPair ↥M) :
    (1 - emptyPair d M p v) * (∏ w ∈ Z, emptyPair d M p w) =
    (sideWeight d M v u p.1 + D (region M d v) p.1 * sideWeight d M v u p.2) *
      (∏ w ∈ Z, emptyPair d M p w) := by
  by_cases h : ∏ w ∈ Z, emptyPair d M p w = 0
  · simp only [h,mul_zero]
  have he : emptyPair d M p u ≠ 0 := fun he => h (prod_eq_zero hu he)
  have hd₁ : D (region M d u) p.1 = 1 := by
    by_cases hh : Disjoint (region M d u) p.1
    · exact if_pos hh
    exact (he (by rw [emptyPair,D,flag,if_neg hh,zero_mul])).elim
  have hd₂ : D (region M d u) p.2 = 1 := by
    by_cases hh : Disjoint (region M d u) p.2
    · exact if_pos hh
    exact (he (by simp [emptyPair,D,flag,hh])).elim
  rw [← sigma,← sigma,hd₁,hd₂,emptyPair]
  ring

/-- The two-site example of signed inclusion-exclusion. -/
theorem two_flags (P Q : Prop) :
    flag (P ∨ Q) = flag P + flag Q - flag P * flag Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [flag,hp,hq]

end
end Paper.ReviewWhole
