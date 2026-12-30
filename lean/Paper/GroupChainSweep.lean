import Paper.BandChainSweep
import Paper.GroupOrder

/-!
# The two orders on an arbitrary grouped partition

We use the same moving-window kernels as `WindowRule.law`, in particular
`rowSampler` for the exact rule. The true prefix law and the intermediate
band law are used only to compare distributions.
-/

set_option autoImplicit false
namespace Paper.GroupChain
open Finset FinalLayer Paper.Circuit Paper.Sampler
open Paper.GroupOrder
open Paper.BandChain (rule seen l1 records Reads factors factors_reads shift band_split
  blockDistance rowDistance blockDistance_le rowDistance_le)
noncomputable section

variable {L N D w k : ℕ} {P : Partition L N D} {T : Finset (Site L)} {p : (Site L → Bool) → ℝ}

theorem history_disjoint_band (T : Finset (Site L)) (P : Partition L N D) (k : ℕ) :
    Disjoint (history T P k) (band T P k) := by
  refine disjoint_left.mpr fun _ hx hy => ?_
  exact (mem_filter.mp hx).2.ne (mem_filter.mp hy).2

theorem history_full (P : Partition L N D) (T : Finset (Site L)) :
    history T P N = T :=
  filter_true_of_mem fun i _ => (grid_mem.mp (blockOf_in_grid P i)).1

theorem history_reads (P : Partition L N D) (q : WindowRule L)
    (T : Finset (Site L)) (w k : ℕ) :
    Reads (history T P k) (factors (history T P k) (rule q T w)) := by
  apply factors_reads Subset.rfl
  intro i hi x y h
  apply q.congr
  intro j hj
  have hplus := retainedWindow_subset P T w i hj
  have htop := (extendedWindow_strip P T w i j (mem_insert_of_mem hplus)).2
  have hband := (row_lt_start_iff P j _).mp htop
  exact h j (mem_filter.mpr ⟨(mem_inter.mp hj).1, hband.trans_le (mem_filter.mp hi).2⟩)

theorem row_seen (P : Partition L N D) {i : Site L}
    (hi : i ∈ band T P k) (w : ℕ) :
    seen (rowMajor L) (fixedWindow T P w k) (band T P k) i = extendedWindow T P w i := by
  rw [extendedWindow_split P, (mem_filter.mp hi).2]
  rfl

theorem block_seen {i : Site L} (hi : i ∈ band T P k) (w : ℕ) :
    seen (blockMajor P) (fixedWindow T P w k) (band T P k) i = blockWindow T P w i := by
  rw [blockWindow, (mem_filter.mp hi).2]
  rfl

theorem block_seen_full (P : Partition L N D) {i : Site L}
    (hi : i ∈ band T P k) (w : ℕ) :
    seen (blockMajor P) (history T P k) (band T P k) i =
      blockWindow T P w i ∪ (T ∩ oldRegion P w (blockOf P i).1) := by
  rw [← block_seen hi w, (mem_filter.mp hi).2, history_split P T w k]
  unfold seen
  rw [union_assoc, union_comm (T ∩ _), ← union_assoc]

theorem row_reads (P : Partition L N D) (q : WindowRule L)
    (T : Finset (Site L)) (w k : ℕ) (i : Site L) (hi : i ∈ band T P k) :
    Reads (seen (rowMajor L) (fixedWindow T P w k) (band T P k) i) (rule q T w i) := by
  rw [row_seen P hi]
  exact Reads.mono (fun _ _ h => q.congr h) (retainedWindow_subset P T w i)

/-- The two weighted band distances in S6a, before division by two. -/
def bandCost (p : (Site L → Bool) → ℝ) (q : WindowRule L)
    (T : Finset (Site L)) (P : Partition L N D) (w k : ℕ) : ℝ :=
  blockDistance p (blockMajor P) (history T P k) (fixedWindow T P w k) (band T P k) +
  rowDistance p (rowMajor L) (history T P k) (fixedWindow T P w k)
    (band T P k) (rule q T w)

theorem sweep_prefix (P : Partition L N D)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (q : WindowRule L)
    (T : Finset (Site L)) (w t : ℕ) :
    l1 (history T P t) (marginalOn p (history T P t))
      (factors (history T P t) (rule q T w)) ≤ ∑ k ∈ range t, bandCost p q T P w k := by
  induction t with
  | zero =>
    have hm (x : Site L → Bool) : marginalOn p ∅ x = 1 := by
      have he : univ.filter (agreeOn (∅ : Finset (Site L)) x) = univ := by
        ext y
        simp [agreeOn]
      rw [marginalOn, he, hs]
    have hz : history T P 0 = ∅ := by simp [history]
    simp [hz, l1, records, factors, hm]
  | succ t ih =>
    have hdis := history_disjoint_band T P t
    have hprod : factors (history T P t ∪ band T P t) (rule q T w) =
        fun x => factors (history T P t) (rule q T w) x * factors (band T P t) (rule q T w) x :=
      funext fun _ => prod_union hdis
    rw [history_succ, hprod, sum_range_succ]
    exact (band_split hp (blockMajor P) (rowMajor L) (fixedWindow_subset_history P T w t)
      hdis (row_reads P q T w t) (fun i => q.bounds (retainedWindow T w i) i)
      (history_reads P q T w t)).trans (add_le_add_right ih _)

/-- S6a for the actual grid, any retained mask and arbitrary normalized
moving-window transitions. Empty bands and zero-mass records are allowed. -/
theorem sweep_split (P : Partition L N D)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (q : WindowRule L) (T : Finset (Site L)) (w : ℕ) :
    2 * tv (marginalDist p T) (q.law T w) ≤
      ∑ k ∈ range N, bandCost p q T P w k := by
  have h := sweep_prefix P hp hs q T w N
  rw [history_full P T] at h
  rw [tv, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact h

/-- The block-order spin shift at a retained site. -/
def blockShift (p : (Site L → Bool) → ℝ) (T : Finset (Site L))
    (P : Partition L N D) (w : ℕ) (i : Site L) : ℝ :=
  residualNorm (residualTable p (blockWindow T P w i)
    (T ∩ oldRegion P w (blockOf P i).1) i)

/-- The physical-row spin shift at a retained site. -/
def rowShift (p : (Site L → Bool) → ℝ) (T : Finset (Site L))
    (P : Partition L N D) (w : ℕ) (i : Site L) : ℝ :=
  residualNorm (residualTable p (retainedWindow T w i)
    (extendedWindow T P w i \ retainedWindow T w i) i)

theorem bandCost_le (P : Partition L N D) (hp : ∀ x, 0 ≤ p x)
    (q : WindowRule L) (T : Finset (Site L)) (w k : ℕ) :
    bandCost p q T P w k ≤ ∑ i ∈ band T P k,
      (blockShift p T P w i + shift p (extendedWindow T P w i) i (rule q T w i)) := by
  have hW := fixedWindow_subset_history P T w k
  have hD := history_disjoint_band T P k
  rw [sum_add_distrib]
  refine add_le_add ((blockDistance_le hp (blockMajor P) hW hD).trans_eq ?_)
    ((rowDistance_le hp (rowMajor L) hW hD (row_reads P q T w k)
      (fun i => q.bounds (retainedWindow T w i) i)).trans_eq ?_)
  · apply sum_congr rfl
    intro i hi
    have hdis : Disjoint (blockWindow T P w i) (T ∩ oldRegion P w (blockOf P i).1) :=
      (blockWindow_disjoint_old P T w i).mono_right inter_subset_right
    rw [blockShift, residualNorm_eq_prediction_diff hp hdis,
      block_seen_full P hi w, block_seen hi w]
    rfl
  · exact sum_congr rfl fun i hi => by rw [row_seen P hi w]

theorem sweep_shifts (P : Partition L N D)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (q : WindowRule L) (T : Finset (Site L)) (w : ℕ) :
    2 * tv (marginalDist p T) (q.law T w) ≤ ∑ i ∈ T,
      (blockShift p T P w i + shift p (extendedWindow T P w i) i (rule q T w i)) := by
  refine (sweep_split P hp hs q T w).trans ?_
  refine (sum_le_sum (fun k _ => bandCost_le P hp q T w k)).trans_eq ?_
  exact sum_fiberwise_of_maps_to (g := fun i => (blockOf P i).1)
    (fun i _ => mem_range.mpr (grid_mem.mp (blockOf_in_grid P i)).1) _

theorem rowShift_eq (P : Partition L N D)
    (hp : ∀ x, 0 ≤ p x) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    rowShift p T P w i =
    shift p (extendedWindow T P w i) i (condFalseOn p (retainedWindow T w i) i) := by
  rw [rowShift, residualNorm_eq_prediction_diff hp disjoint_sdiff,
    union_sdiff_of_subset (retainedWindow_subset P T w i)]
  rfl

/-- S6c. Both residuals are spin shifts evaluated in the same true law.
Only retained targets contribute. -/
theorem rowSampler_tv (P : Partition L N D)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (T : Finset (Site L)) (w : ℕ) :
    2 * tv (marginalDist p T) (rowSampler p T w) ≤
      (∑ i ∈ T, rowShift p T P w i) + ∑ i ∈ T, blockShift p T P w i := by
  rw [add_comm, ← sum_add_distrib]
  refine (sweep_shifts P hp hs (WindowRule.exactRule hp) T w).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [rowShift_eq P hp]; rfl

end
end Paper.GroupChain
