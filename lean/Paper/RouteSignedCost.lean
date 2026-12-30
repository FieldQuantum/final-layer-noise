import Paper.RouteSignedParity

/-!
# Summing the static S11 expansion

The uniform estimate is applied separately to each pair of choices before
using the cardinality bound. The intermediate bound retains the actual
number of surviving terms.
-/
set_option autoImplicit false
namespace Paper.RouteSigned
open Finset Real MeasureTheory FinalLayer Paper.DepthProof Paper.ShellJoint
open scoped Classical
noncomputable section

/-- Deleting contradictory tuples is equivalent to removing W from each
individual neighbor list before choosing a nonempty subset. -/
theorem surviving_pi (N : ℕ) (W : Finset Point) :
    surviving N W = W.pi (fun v => ((neighbors N v \ W).powerset.erase ∅)) := by
  ext f
  rw [surviving, mem_filter, mem_pi]
  constructor
  · rintro ⟨hf,hd⟩ v hv
    obtain ⟨hne,hs⟩ := mem_localChoices.mp (mem_pi.mp hf v hv)
    refine mem_erase.mpr ⟨hne.ne_empty,mem_powerset.mpr ?_⟩
    intro w hw
    refine mem_sdiff.mpr ⟨hs hw,disjoint_right.mp hd ?_⟩
    exact mem_biUnion.mpr ⟨v,hv,by rw [atPoint,dif_pos hv]; exact hw⟩
  · intro h
    have hs (v : Point) (hv : v ∈ W) : f v hv ⊆ neighbors N v \ W :=
      mem_powerset.mp (mem_erase.mp (h v hv)).2
    refine ⟨mem_pi.mpr ?_, disjoint_right.mpr ?_⟩
    · exact fun v hv => mem_localChoices.mpr
        ⟨nonempty_iff_ne_empty.mpr (mem_erase.mp (h v hv)).1, (hs v hv).trans sdiff_subset⟩
    · intro w hw
      obtain ⟨v,hv,hw⟩ := mem_biUnion.mp hw
      rw [atPoint,dif_pos hv] at hw
      exact (mem_sdiff.mp (hs v hv hw)).2

theorem surviving_card (N : ℕ) (W : Finset Point) :
    (surviving N W).card = ∏ v ∈ W, (2^(neighbors N v \ W).card - 1) := by
  rw [surviving_pi, card_pi]
  exact prod_congr rfl fun _ _ => by
    rw [card_erase_of_mem (empty_mem_powerset _), card_powerset]

/-- No shell values enter this criterion for the existence of a formal
term before evaluating the multipliers. -/
theorem branches_nonempty_iff (N : ℕ) (W : Finset Point) :
    (branches N W).Nonempty ↔ ∀ v ∈ W, ∃ w ∈ neighbors N v, w ∉ W := by
  constructor
  · rintro ⟨b,hb⟩ v hv
    obtain ⟨hf,hd,_⟩ := branch_data hb
    obtain ⟨w,hw,hm,_⟩ := designated hf v hv
    exact ⟨w,(selection_at hf v hv).2 hw,disjoint_right.mp hd hm⟩
  · intro h
    have hs : (surviving N W).Nonempty := by
      rw [surviving_pi,pi_nonempty]
      intro v hv
      obtain ⟨w,hw,hn⟩ := h v hv
      exact ⟨{w},mem_erase.mpr ⟨(singleton_nonempty w).ne_empty,
        mem_powerset.mpr (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hw,hn⟩))⟩⟩
    obtain ⟨f,hf⟩ := hs
    exact sigma_nonempty.mpr ⟨f,hf,card_pos.mp (by rw [firstChoices_card]; positivity)⟩

theorem empty_branches_card (N : ℕ) : (branches N ∅).card = 1 := by
  rw [branches_card]
  have he (f : Selection ∅) : merged f = ∅ := by simp [merged]
  simp only [he,card_empty,pow_zero,sum_const,smul_eq_mul,mul_one,surviving_card,prod_empty]

variable {I Ω : Type*} [DecidableEq I] [Fintype I] [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {m : Ω → Finset I → ℝ}
  {N : ℕ} {W : Finset Point} {Q : Point → ℕ → Finset I} {x : ℝ}

theorem branch_bound (hx : 1 ≤ x) (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x)
    (i j : I) (hW : W ⊆ grid N) (b : Branch W) (hb : b ∈ branches N W) :
    charge ν m i j (passes N Q b) ≤ branchBudget x W.card := by
  have hm := merged_le (branch_data hb).1
  have hu : W.card + (merged b.1).card ≤ 5 * W.card := by omega
  refine (branch_exact_cost hf hc i j hW b hb).trans ?_
  refine le_trans (le_of_eq ?_) (branch_cost hx hu (required_count W (merged b.1) (atPoint b.2)))
  rw [Nat.cast_add]
  congr 3
  ring

theorem counted_cost (hx : 1 ≤ x) (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x)
    (i j : I) (hW : W ⊆ grid N) :
    (∫ u, rootCost m i j (fun S => mark W (defects N Q S)) u ∂ν) ≤
      ((branches N W).card : ℝ) * branchBudget x W.card := by
  refine (charge_expansion hf i j hW Q).trans
    ((sum_le_sum (branch_bound hx hf hc i j hW)).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul]

theorem counted_le_total (x : ℝ) (N : ℕ) (W : Finset Point) :
    ((branches N W).card : ℝ) * branchBudget x W.card ≤ total x W.card := by
  have hn : ((branches N W).card : ℝ) ≤ 15^W.card * 6000^(4*W.card) := by
    exact_mod_cast branches_le N W
  refine (mul_le_mul_of_nonneg_right hn (branchBudget_nonneg x W.card)).trans ?_
  rw [mul_assoc, ← neighbor_count x W.card]
  exact mul_le_mul_of_nonneg_left (first_count x le_rfl) (by positivity)

end
end Paper.RouteSigned
