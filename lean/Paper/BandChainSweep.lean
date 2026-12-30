import Paper.BandChainSplit
import Paper.BlockOrder

/-!
# The two orders of the physical sweep

We use the same moving-window kernels as `WindowRule.law`, in particular
`rowSampler` for the exact rule. The true prefix law and the intermediate
band law are used only to compare distributions.
-/

set_option autoImplicit false
namespace Paper.BandChain
open Finset FinalLayer Paper.Circuit Paper.CoarseGrid Paper.Sampler
open Paper.BandGeometry Paper.BlockOrder
noncomputable section

variable {L d w k : ℕ} {T : Finset (Site L)} {p : (Site L → Bool) → ℝ}

/-- A normalized moving-window kernel, indexed by sites in the full grid. -/
def rule (q : WindowRule L) (T : Finset (Site L)) (w : ℕ) (i : Site L) :=
  q.prob (retainedWindow T w i) i

theorem history_disjoint_band (T : Finset (Site L)) (d k : ℕ) :
    Disjoint (history T d k) (band T d k) := by
  refine disjoint_left.mpr fun _ hx hy => ?_
  exact (mem_filter.mp hx).2.ne (mem_filter.mp hy).2

theorem history_full (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (T : Finset (Site L)) :
    history T d (N_of_Ld L d) = T :=
  filter_true_of_mem fun i _ => (grid_mem.mp (blockOf_in_grid hd hN i)).1

theorem history_reads (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (q : WindowRule L)
    (T : Finset (Site L)) (w k : ℕ) :
    Reads (history T d k) (factors (history T d k) (rule q T w)) := by
  apply factors_reads Subset.rfl
  intro i hi x y h
  apply q.congr
  intro j hj
  have hplus := retainedWindow_subset hd hN T w i hj
  have htop := (extendedWindow_strip hd hN T w i j (mem_insert_of_mem hplus)).2
  have hband := (row_lt_start_iff hd hN j _).mp htop
  exact h j (mem_filter.mpr ⟨(mem_inter.mp hj).1, hband.trans_le (mem_filter.mp hi).2⟩)

theorem row_seen (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) {i : Site L}
    (hi : i ∈ band T d k) (w : ℕ) :
    seen (rowMajor L) (fixedWindow T d w k) (band T d k) i = extendedWindow T d w i := by
  rw [extendedWindow_split hd hN, (mem_filter.mp hi).2]
  rfl

theorem block_seen {i : Site L} (hi : i ∈ band T d k) (w : ℕ) :
    seen (blockMajor L d) (fixedWindow T d w k) (band T d k) i = blockWindow T d w i := by
  rw [blockWindow, (mem_filter.mp hi).2]
  rfl

theorem block_seen_full (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) {i : Site L}
    (hi : i ∈ band T d k) (w : ℕ) :
    seen (blockMajor L d) (history T d k) (band T d k) i =
      blockWindow T d w i ∪ (T ∩ oldRegion L d w (blockOf L d i).1) := by
  rw [← block_seen hi w, (mem_filter.mp hi).2, history_split hd hN T w k]
  unfold seen
  rw [union_assoc, union_comm (T ∩ _), ← union_assoc]

theorem row_reads (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (q : WindowRule L)
    (T : Finset (Site L)) (w k : ℕ) (i : Site L) (hi : i ∈ band T d k) :
    Reads (seen (rowMajor L) (fixedWindow T d w k) (band T d k) i) (rule q T w i) := by
  rw [row_seen hd hN hi]
  exact Reads.mono (fun _ _ h => q.congr h) (retainedWindow_subset hd hN T w i)

/-- The two weighted band distances in S6a, before division by two. -/
def bandCost (p : (Site L → Bool) → ℝ) (q : WindowRule L)
    (T : Finset (Site L)) (d w k : ℕ) : ℝ :=
  blockDistance p (blockMajor L d) (history T d k) (fixedWindow T d w k) (band T d k) +
  rowDistance p (rowMajor L) (history T d k) (fixedWindow T d w k)
    (band T d k) (rule q T w)

theorem sweep_prefix (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (q : WindowRule L)
    (T : Finset (Site L)) (w t : ℕ) :
    l1 (history T d t) (marginalOn p (history T d t))
      (factors (history T d t) (rule q T w)) ≤ ∑ k ∈ range t, bandCost p q T d w k := by
  induction t with
  | zero =>
    have hm (x : Site L → Bool) : marginalOn p ∅ x = 1 := by
      have he : univ.filter (agreeOn (∅ : Finset (Site L)) x) = univ := by
        ext y
        simp [agreeOn]
      rw [marginalOn, he, hs]
    have hz : history T d 0 = ∅ := by simp [history]
    simp [hz, l1, records, factors, hm]
  | succ t ih =>
    have hdis := history_disjoint_band T d t
    have hprod : factors (history T d t ∪ band T d t) (rule q T w) =
        fun x => factors (history T d t) (rule q T w) x * factors (band T d t) (rule q T w) x :=
      funext fun _ => prod_union hdis
    rw [history_succ, hprod, sum_range_succ]
    exact (band_split hp (blockMajor L d) (rowMajor L) (fixedWindow_subset_history hd hN T w t)
      hdis (row_reads hd hN q T w t) (fun i => q.bounds (retainedWindow T w i) i)
      (history_reads hd hN q T w t)).trans (add_le_add_right ih _)

/-- S6a for the actual grid, any retained mask and arbitrary normalized
moving-window transitions. Empty bands and zero-mass records are allowed. -/
theorem sweep_split (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (q : WindowRule L) (T : Finset (Site L)) (w : ℕ) :
    2 * tv (marginalDist p T) (q.law T w) ≤
      ∑ k ∈ range (N_of_Ld L d), bandCost p q T d w k := by
  have h := sweep_prefix hd hN hp hs q T w (N_of_Ld L d)
  rw [history_full hd hN T] at h
  rw [tv, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact h

/-- The block-order spin shift at a retained site. -/
def blockShift (p : (Site L → Bool) → ℝ) (T : Finset (Site L))
    (d w : ℕ) (i : Site L) : ℝ :=
  residualNorm (residualTable p (blockWindow T d w i)
    (T ∩ oldRegion L d w (blockOf L d i).1) i)

/-- The physical-row spin shift at a retained site. -/
def rowShift (p : (Site L → Bool) → ℝ) (T : Finset (Site L))
    (d w : ℕ) (i : Site L) : ℝ :=
  residualNorm (residualTable p (retainedWindow T w i)
    (extendedWindow T d w i \ retainedWindow T w i) i)

theorem bandCost_le (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (hp : ∀ x, 0 ≤ p x)
    (q : WindowRule L) (T : Finset (Site L)) (w k : ℕ) :
    bandCost p q T d w k ≤ ∑ i ∈ band T d k,
      (blockShift p T d w i + shift p (extendedWindow T d w i) i (rule q T w i)) := by
  have hW := fixedWindow_subset_history hd hN T w k
  have hD := history_disjoint_band T d k
  rw [sum_add_distrib]
  refine add_le_add ((blockDistance_le hp (blockMajor L d) hW hD).trans_eq ?_)
    ((rowDistance_le hp (rowMajor L) hW hD (row_reads hd hN q T w k)
      (fun i => q.bounds (retainedWindow T w i) i)).trans_eq ?_)
  · apply sum_congr rfl
    intro i hi
    have hdis : Disjoint (blockWindow T d w i) (T ∩ oldRegion L d w (blockOf L d i).1) :=
      (blockWindow_disjoint_old hd hN T w i).mono_right inter_subset_right
    rw [blockShift, residualNorm_eq_prediction_diff hp hdis,
      block_seen_full hd hN hi w, block_seen hi w]
    rfl
  · exact sum_congr rfl fun i hi => by rw [row_seen hd hN hi w]

theorem sweep_shifts (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (q : WindowRule L) (T : Finset (Site L)) (w : ℕ) :
    2 * tv (marginalDist p T) (q.law T w) ≤ ∑ i ∈ T,
      (blockShift p T d w i + shift p (extendedWindow T d w i) i (rule q T w i)) := by
  refine (sweep_split hd hN hp hs q T w).trans ?_
  refine (sum_le_sum (fun k _ => bandCost_le hd hN hp q T w k)).trans_eq ?_
  exact sum_fiberwise_of_maps_to (g := fun i => (blockOf L d i).1)
    (fun i _ => mem_range.mpr (grid_mem.mp (blockOf_in_grid hd hN i)).1) _

theorem rowShift_eq (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hp : ∀ x, 0 ≤ p x) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    rowShift p T d w i =
    shift p (extendedWindow T d w i) i (condFalseOn p (retainedWindow T w i) i) := by
  rw [rowShift, residualNorm_eq_prediction_diff hp disjoint_sdiff,
    union_sdiff_of_subset (retainedWindow_subset hd hN T w i)]
  rfl

/-- S6c. Both residuals are spin shifts evaluated in the same true law.
Only retained targets contribute. -/
theorem rowSampler_tv (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (T : Finset (Site L)) (w : ℕ) :
    2 * tv (marginalDist p T) (rowSampler p T w) ≤
      (∑ i ∈ T, rowShift p T d w i) + ∑ i ∈ T, blockShift p T d w i := by
  rw [add_comm, ← sum_add_distrib]
  refine (sweep_shifts hd hN hp hs (WindowRule.exactRule hp) T w).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [rowShift_eq hd hN hp]; rfl

end
end Paper.BandChain
