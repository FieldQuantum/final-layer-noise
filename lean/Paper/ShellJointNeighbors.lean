import Paper.ShellJointMiss

/-!
# Designating inactive neighbors

The underlying relation `side` is reflexive. A center required to be active
cannot itself be its designated inactive neighbor. Removing this diagonal
leaves at most four alternatives and hence at most fifteen nonempty terms
in inclusion-exclusion. Repeated neighbors enter a set union at each step.
-/
set_option autoImplicit false
namespace Paper.ShellJoint
open Finset Real MeasureTheory FinalLayer Paper.DepthProof
open scoped Classical
noncomputable section

def neighbors (N : ℕ) (v : Point) : Finset Point :=
  (grid N).filter fun w => w ≠ v ∧ side v w

theorem mem_neighbors {N : ℕ} {v w : Point} :
    w ∈ neighbors N v ↔ w ∈ grid N ∧ w ≠ v ∧ side v w := by
  simp only [neighbors,mem_filter]

theorem neighbors_card (N : ℕ) (v : Point) : (neighbors N v).card ≤ 4 := by
  let T : Finset Point :=
    {(v.1+1,v.2), (v.1-1,v.2), (v.1,v.2+1), (v.1,v.2-1)}
  have hsub : neighbors N v ⊆ T := by
    intro w hw
    obtain ⟨_,hne,hs⟩ := mem_neighbors.mp hw
    have hn : ¬ (w.1 = v.1 ∧ w.2 = v.2) := fun h => hne (Prod.ext h.1 h.2)
    unfold side touch at hs
    simp only [T, mem_insert, mem_singleton, Prod.ext_iff]
    omega
  apply (card_le_card hsub).trans
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  simp

variable {ξ : Type*} {C : (ξ → Prop) → ℝ}
  {N : ℕ} {W : Finset Point} {K : ℝ}

/-- W is the set of active centers, J the subset still requiring an
inactive neighbor, and M the set of neighbors already designated. -/
def pending (N : ℕ) (W J M A : Finset Point) : Prop :=
  W ⊆ A ∧ (∀ v ∈ J, ∃ w ∈ neighbors N v, w ∉ A) ∧ ∀ w ∈ M, w ∉ A

theorem pending_step (N : ℕ) (W J M A : Finset Point) (v : Point) :
    pending N W (insert v J) M A ↔
      pending N W J M A ∧ ∃ w ∈ neighbors N v, w ∉ A := by
  simp only [pending,forall_mem_insert]
  tauto

theorem pending_union (N : ℕ) (W J M T A : Finset Point) :
    pending N W J (M ∪ T) A ↔ pending N W J M A ∧ ∀ w ∈ T, w ∉ A := by
  simp only [pending,forall_mem_union]
  tauto

theorem neighbor_expansion (h : Signed C) (A : ξ → Finset Point) (hK : 0 ≤ K)
    (hb : ∀ M ⊆ grid N, M.card ≤ 4*W.card → (∀ v ∈ W, ∃ w ∈ M, side v w) →
      C (fun p => W ⊆ A p ∧ ∀ v ∈ M, v ∉ A p) ≤ K)
    (J M : Finset Point) (hM : M ⊆ grid N) (hm : M.card + 4*J.card ≤ 4*W.card)
    (hdone : ∀ v ∈ W, v ∉ J → ∃ w ∈ M, side v w) :
    C (fun p => pending N W J M (A p)) ≤ 15^J.card * K := by
  induction J using Finset.induction_on generalizing M with
  | empty =>
    simpa [pending] using hb M hM (by simpa using hm) (fun v hv => hdone v hv (by simp))
  | @insert v J hv ih =>
    rw [card_insert_of_not_mem hv] at hm ⊢
    have hcount : (2:ℝ)^(neighbors N v).card - 1 ≤ 15 := by
      have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (neighbors_card N v)
      linarith
    have he := funext fun p => propext (pending_step N W J M (A p) v)
    rw [he, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcount (by positivity))
    apply h.exists_bound (neighbors N v) (fun p => pending N W J M (A p))
      (fun w p => w ∉ A p)
    intro T hT hne
    have hMT : M ∪ T ⊆ grid N := union_subset hM (fun _ hw => (mem_neighbors.mp (hT hw)).1)
    have hsize : (M ∪ T).card + 4*J.card ≤ 4*W.card := by
      have ht := (card_le_card hT).trans (neighbors_card N v)
      have hu := card_union_le M T
      omega
    have hdone' (u) (hu : u ∈ W) (hu' : u ∉ J) : ∃ w ∈ M ∪ T, side u w := by
      by_cases heq : u = v
      · subst u
        obtain ⟨w,hw⟩ := hne
        exact ⟨w,mem_union.mpr (Or.inr hw),(mem_neighbors.mp (hT hw)).2.2⟩
      · obtain ⟨w,hw,hs⟩ := hdone u hu (by simp [heq,hu'])
        exact ⟨w,mem_union.mpr (Or.inl hw),hs⟩
    rw [← show (fun p => pending N W J (M ∪ T) (A p)) =
        (fun p => pending N W J M (A p) ∧ ∀ w ∈ T, w ∉ A p) from
      funext fun p => propext (pending_union N W J M T (A p))]
    exact ih _ hMT hsize hdone'

variable {I Ω : Type*} [DecidableEq I]

omit [DecidableEq I] in
theorem defects_iff (N : ℕ) (Q : Point → ℕ → Finset I) (W : Finset Point) (S : Finset I) :
    W ⊆ defects N Q S ↔ pending N W W ∅ (active N Q S) := by
  have hd (v : Point) : v ∈ defects N Q S ↔ v ∈ active N Q S ∧
      ∃ w ∈ grid N, side v w ∧ w ∉ active N Q S := by
    simp only [DepthProof.defects,mem_filter]
  constructor
  · intro h
    refine ⟨fun v hv => ((hd v).mp (h hv)).1,?_,by simp⟩
    intro v hv
    obtain ⟨ha,w,hw,hs,hn⟩ := (hd v).mp (h hv)
    exact ⟨w,mem_neighbors.mpr ⟨hw,fun he => hn (he.symm ▸ ha),hs⟩,hn⟩
  · intro h v hv
    obtain ⟨w,hw,hn⟩ := h.2.1 v hv
    obtain ⟨hw,_,hs⟩ := mem_neighbors.mp hw
    exact (hd v).mpr ⟨h.1 hv,w,hw,hs,hn⟩

variable [Fintype I] [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {m : Ω → Finset I → ℝ} {x : ℝ} {Q : Point → ℕ → Finset I}

/-- The signed determinant estimate for every prescribed set, including the
empty set. The one-copy estimate is invoked with the empty family in that case. -/
theorem defect_cost (hx : 1 ≤ x) (hf : FlipLaw ν m) (hc : OneCopy ν m N Q x)
    (i j : I) (hW : W ⊆ grid N) :
    (∫ u, rootCost m i j (fun S => mark W (defects N Q S)) u ∂ν) ≤ total x W.card := by
  have he := funext fun p : SupportPair I => propext (defects_iff N Q W (occupied p))
  rw [charge_mark, he, ← neighbor_count]
  exact neighbor_expansion (charge_signed hf i j) (fun p => active N Q (occupied p))
    (missBudget_nonneg x W.card) (fun _ hM => inactive_cost hx hf hc i j hW hM)
    W ∅ (empty_subset _) (by simp) (fun _ hv hn => (hn hv).elim)

end
end Paper.ShellJoint
