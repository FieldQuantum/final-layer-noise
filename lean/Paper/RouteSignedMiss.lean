import Paper.RouteSignedNeighbors

/-!
# Prescribing first misses on the merged inactive set

Each surviving tuple has its own domain of first-miss assignments. The
dependent sum of these finite sets is the full list of terms before hits
are assigned to copies. All identities hold on the ordered support pair.
-/
set_option autoImplicit false
namespace Paper.RouteSigned
open Finset FinalLayer Paper.DepthProof Paper.ShellJoint Paper.ShellJoint.Walsh
open scoped Classical
noncomputable section

variable {N : ℕ} {W M : Finset Point}

abbrev First (M : Finset Point) := ∀ w ∈ M, ℕ

def firstChoices (M : Finset Point) : Finset (First M) := M.pi fun _ => Icc 1 6000

theorem firstChoices_card (M : Finset Point) : (firstChoices M).card = 6000^M.card := by
  rw [firstChoices, card_pi]
  simp only [Nat.card_Icc, Nat.add_sub_cancel, prod_const]

abbrev Branch (W : Finset Point) := (f : Selection W) × First (merged f)

def branches (N : ℕ) (W : Finset Point) : Finset (Branch W) :=
  (surviving N W).sigma fun f => firstChoices (merged f)

theorem branches_card (N : ℕ) (W : Finset Point) :
    (branches N W).card = ∑ f ∈ surviving N W, 6000^(merged f).card := by
  simp only [branches, card_sigma, firstChoices_card]

/-- The counts depend on the actual union before taking the uniform bound. -/
theorem branches_le (N : ℕ) (W : Finset Point) :
    (branches N W).card ≤ 15^W.card * 6000^(4*W.card) := by
  rw [branches_card]
  refine (sum_le_sum (g := fun _ => 6000^(4*W.card)) ?_).trans ?_
  · exact fun _ hf => Nat.pow_le_pow_right (by decide) (merged_le (mem_filter.mp hf).1)
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (surviving_le N W)

variable {b : Branch W}

theorem branch_data (hb : b ∈ branches N W) :
    b.1 ∈ selections N W ∧ Disjoint W (merged b.1) ∧
      ∀ w ∈ merged b.1, atPoint b.2 w ∈ Icc 1 6000 := by
  obtain ⟨hf,ha⟩ := mem_sigma.mp hb
  exact ⟨(mem_filter.mp hf).1, (mem_filter.mp hf).2, atPoint_mem ha⟩

/-- The exact hit count for the current branch. -/
theorem hits_card (hb : b ∈ branches N W) :
    (hits (W ∪ merged b.1) (required W (atPoint b.2))).card =
      6000*W.card + ∑ w ∈ merged b.1, (atPoint b.2 w - 1) := by
  have hd := (branch_data hb).2.1
  rw [hits, card_sigma, sum_union hd]
  congr 1
  · rw [sum_congr rfl (g := fun _ => 6000) (by
      intro v hv
      rw [required, if_pos hv, Nat.card_Icc, Nat.add_sub_cancel]),
      sum_const, smul_eq_mul, mul_comm]
  · exact sum_congr rfl fun w hw => by
      rw [required, if_neg (disjoint_right.mp hd hw), Nat.card_Ico]

/-- The chosen witness belongs to this center's subset on W. Inactive
centers designate themselves, so every inactive center still occurs. -/
theorem designation (hb : b ∈ branches N W) :
    ∃ z : Point → Point,
      (∀ v ∈ W, z v ∈ atPoint b.1 v ∧ z v ≠ v ∧ side v (z v)) ∧
      (∀ w ∈ merged b.1, z w = w) ∧
      (∀ v ∈ W ∪ merged b.1, z v ∈ merged b.1) := by
  obtain ⟨hf,hd,_⟩ := branch_data hb
  choose! y hy hm hn hs using designated hf
  let z (v : Point) := if v ∈ W then y v else v
  refine ⟨z,?_,?_,?_⟩
  · intro v hv
    rw [show z v = y v from if_pos hv]
    exact ⟨hy v hv,hn v hv,hs v hv⟩
  · exact fun w hw => if_neg (disjoint_right.mp hd hw)
  · intro v hv
    by_cases h : v ∈ W
    · rw [show z v = y v from if_pos h]
      exact hm v h
    · rw [show z v = v from if_neg h]
      exact (mem_union.mp hv).resolve_left h

variable {I : Type*} [DecidableEq I]

/-- Repeating the specified average at the active centers leaves exactly
the same common miss set, even for overlapping physical shells. -/
theorem designated_misses (hb : b ∈ branches N W) (Q : Point → ℕ → Finset I) :
    ∃ z : Point → Point,
      (∀ v ∈ W, z v ∈ atPoint b.1 v ∧ z v ≠ v ∧ side v (z v)) ∧
      (∀ w ∈ merged b.1, z w = w) ∧
      (∀ v ∈ W ∪ merged b.1, z v ∈ grid N ∧ atPoint b.2 (z v) ∈ Icc 1 6000) ∧
      (W ∪ merged b.1).biUnion (fun v => Q (z v) (atPoint b.2 (z v))) =
        misses Q (merged b.1) (atPoint b.2) := by
  obtain ⟨z,hw,hself,hmem⟩ := designation hb
  obtain ⟨hf,_,ha⟩ := branch_data hb
  refine ⟨z,hw,hself,fun v hv => ⟨merged_subset hf (hmem v hv),ha _ (hmem v hv)⟩,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨v,hv,hi⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨z v,hmem v hv,hi⟩
  · intro hi
    obtain ⟨w,hw,hi⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨w,mem_union.mpr (Or.inr hw),by rw [hself w hw]; exact hi⟩

/-- A fixed summand of the first-miss identity in the manuscript. -/
theorem first_factor (Q : Point → ℕ → Finset I) (w : Point) (a : ℕ) (p : SupportPair I) :
    (1 - H (Q w a) p) * (∏ k ∈ Ico 1 a, H (Q w k) p) = flag (firstMiss Q w a p) := by
  simp only [tensor_hit]
  by_cases h : Disjoint (Q w a) (occupied p)
  · have hp : 1 - flag (¬Disjoint (Q w a) (occupied p)) = 1 := by simp [flag,h]
    rw [hp,one_mul,firstMiss,and_iff_right h]
    by_cases hh : ∀ k ∈ Ico 1 a, ¬Disjoint (Q w k) (occupied p)
    · exact (prod_eq_one (fun k hk => if_pos (hh k hk))).trans (if_pos hh).symm
    rw [flag, if_neg hh]
    push_neg at hh
    obtain ⟨k,hk,hd⟩ := hh
    exact prod_eq_zero hk (if_neg (not_not.mpr hd))
  · simp [flag,firstMiss,h]

/-- The entire product on M has exactly one summation coordinate per
distinct inactive center. -/
theorem first_product (hM : M ⊆ grid N) (Q : Point → ℕ → Finset I) (p : SupportPair I) :
    (∏ w ∈ M, (1 - C Q w p)) =
      ∑ a ∈ firstChoices M, flag (∀ w ∈ M, firstMiss Q w (atPoint a w) p) := by
  rw [prod_congr rfl (fun w hw => first_miss_expansion (Q := Q) (hM hw) p)]
  simp_rw [first_factor]
  rw [prod_choices M (fun _ => Icc 1 6000) (fun w a => flag (firstMiss Q w a p))]
  exact sum_congr rfl fun _ _ => (flag_all M _).symm

def passes (N : ℕ) (Q : Point → ℕ → Finset I) (b : Branch W) (p : SupportPair I) : Prop :=
  W ⊆ active N Q (occupied p) ∧ ∀ w ∈ merged b.1, firstMiss Q w (atPoint b.2 w) p

theorem passes_iff (hW : W ⊆ grid N) (hb : b ∈ branches N W)
    (Q : Point → ℕ → Finset I) (p : SupportPair I) :
    passes N Q b p ↔
      test Q (hits (W ∪ merged b.1) (required W (atPoint b.2))) (occupied p) ∧
        Disjoint (misses Q (merged b.1) (atPoint b.2)) (occupied p) :=
  firstMiss_test hW (branch_data hb).2.1 Q (atPoint b.2) p

/-- The complete signed expansion on a Walsh pair, before parity selection. -/
theorem product_expansion (hW : W ⊆ grid N) (Q : Point → ℕ → Finset I) (p : SupportPair I) :
    (∏ v ∈ W, defect N Q v p) =
      ∑ b ∈ branches N W, branchSign b.1 * flag (passes N Q b p) := by
  rw [defect_expansion hW, branches, sum_sigma]
  refine sum_congr rfl fun f hf => ?_
  rw [prescribed, active_product hW, first_product (merged_subset (mem_filter.mp hf).1),
    mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : W ⊆ active N Q (occupied p) <;> simp [flag,passes,h]

end
end Paper.RouteSigned
