import Paper.ReviewTensorCut

/-!
# The row history, the record and its true weight

Retained bits stay in the output register after their last use in a
transition. Marginalizing the true prefix to any retained record gives
its true cylinder mass.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer

open Paper.Sampler Paper.Circuit Paper.IntegerQuery

variable {L b : ℕ} {p : (Site L → Bool) → ℝ}

theorem history_partition (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    retainedWindow T w i ∪ retainedOld T w i = T ∩ pastOf i ∧
      Disjoint (retainedWindow T w i) (retainedOld T w i) := by
  constructor
  · ext j
    simp only [retainedWindow, retainedOld, oldOf, windowOf, mem_inter, mem_filter,
      mem_sdiff, mem_union]
    tauto
  · simp only [disjoint_left, retainedWindow, retainedOld, oldOf, mem_inter, mem_sdiff]
    exact fun _ ha hb => hb.2.2 ha.2

theorem exact_history (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (T : Finset (Site L)) (w : ℕ) (z : ↥T → Bool) :
    (∏ i ∈ T, condBitOn p (retainedWindow T w i ∪ retainedOld T w i)
      i (pad T z) (pad T z i)) = marginalDist p T z := by
  simp_rw [fun i => (history_partition T w i).1]
  have h := exact_prefix_prod hp hs T (L*L) le_rfl (pad T z)
  rw [prefixSites_full, inter_univ] at h
  exact h

theorem skipped (T : Finset (Site L)) (w : ℕ) {j : Site L} (hj : j ∉ T) :
    ∀ i, j ∉ retainedWindow T w i ∧ j ∉ retainedOld T w i := by
  simp [retainedWindow, retainedOld, hj]

theorem stored (T : Finset (Site L)) (w : ℕ) (E : Site L → List (WordGate L))
    (seed : ↥T → Fin (2^b)) (i : ↥T) {t : ℕ} (ht : rank i.val < t) :
    let B := retainedWindow T w
    sweep T B E seed t i.val =
      draw (E i) (B i) i (sweep T B E seed (rank i.val)) b (seed i) := by
  intro B
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases he : rank i.val = t
    · subst t
      simp [sweep, i.property]
    · simpa only [sweep, if_neg he] using ih (by omega)

theorem record_mass (H B : Finset (Site L)) (hB : B ⊆ H) (x : Site L → Bool) :
    (∑ z : ↥H → Bool, if agreeOn B x (pad H z) then marginalDist p H z else 0) =
      marginalOn p B x := by
  unfold marginalOn
  rw [sum_filter, ← sum_fiberwise_of_maps_to (g := Sampler.restrict H)
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro z _
  have hf : univ.filter (fun y => Sampler.restrict H y = z) =
      univ.filter (agreeOn H (pad H z)) := by
    ext y
    simp only [mem_filter, funext_iff, agreeOn_pad_iff Subset.rfl, Sampler.restrict]
  rw [hf]
  have he (y) (hy : y ∈ univ.filter (agreeOn H (pad H z))) :
      agreeOn B x y ↔ agreeOn B x (pad H z) := by
    have h := (mem_filter.mp hy).2
    exact ⟨fun a j hj => (h j (hB hj)).symm.trans (a j hj),
      fun a j hj => (h j (hB hj)).trans (a j hj)⟩
  rw [marginalDist, marginalOn, ite_sum_zero]
  exact sum_congr rfl fun y hy => if_congr (he y hy).symm rfl rfl

end
end Paper.ReviewTensor
