import Paper.RouteSphereSlices

/-!
# S4. Swapping a prefix of two independent tuples

Splitting the two tuples into coordinate pairs and swapping each pair
in the prefix preserves the product law. The shared coordinates and
the two distinct draws at the next site therefore have a product law.
This identifies every step of the sign chain with a pair of draws
from the same slice.
-/
set_option autoImplicit false

namespace Paper.RouteSphere
open MeasureTheory FinalLayer Paper.ReviewMaskavg.Surface
noncomputable section

variable {m : ℕ}
abbrev Pair (m : ℕ) := Cube m Sphere × Cube m Sphere
abbrev pairLaw (m : ℕ) := (axes law m).prod (axes law m)

def exchange (k : ℕ) (p : Pair m) : Pair m :=
  (splice k p.1 p.2,splice k p.2 p.1)

theorem exchange_law (k : ℕ) : MeasurePreserving (exchange k) (pairLaw m) (pairLaw m) := by
  let flip := fun i : Fin m => fun q : Sphere × Sphere => if i.val < k then q.swap else q
  have hflip (i : Fin m) : MeasurePreserving (flip i) (law.prod law) (law.prod law) := by
    by_cases hi : i.val < k
    · simpa only [flip,if_pos hi] using
        (Measure.measurePreserving_swap : MeasurePreserving Prod.swap
          (law.prod law) (law.prod law))
    simpa only [flip,if_neg hi] using MeasurePreserving.id (law.prod law)
  have h := measurePreserving_arrowProdEquivProdArrow Sphere Sphere (Fin m)
    (fun _ => law) (fun _ => law)
  let F := fun p : Pair m =>
    ((fun j => (flip j (p.1 j,p.2 j)).1),fun j => (flip j (p.1 j,p.2 j)).2)
  have he : exchange k = F := by
    funext p
    apply Prod.ext <;> funext i <;> by_cases hi : i.val < k <;>
      simp only [F,flip,exchange,splice,hi,↓reduceIte,Prod.swap_prod_mk]
  rw [he]
  exact h.comp ((measurePreserving_pi _ _ hflip).comp (MeasurePreserving.symm _ h))

def shared (i : Fin (m+1)) (p : Pair (m+1)) : Cube m Sphere × Sphere × Sphere :=
  (i.removeNth (splice i.val p.1 p.2), p.1 i, p.2 i)

/-- The joint law of the shared coordinates, the old axis and the fresh axis. -/
theorem shared_law (i : Fin (m+1)) :
    MeasurePreserving (shared i) (pairLaw (m+1)) ((axes law m).prod (law.prod law)) := by
  have h₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => law) i
  have h₂ := (Measure.measurePreserving_swap.comp h₁).prod (eval_law law i)
  have h₃ := (measurePreserving_prodAssoc (axes law m) law law).comp
    (h₂.comp (exchange_law i.val))
  change MeasurePreserving (fun p : Pair (m+1) =>
    (i.removeNth (splice i.val p.1 p.2),splice i.val p.1 p.2 i,splice i.val p.2 p.1 i)) _ _ at h₃
  simpa only [shared,splice,lt_self_iff_false,if_false] using h₃

theorem shared_before (i : Fin (m+1)) (p : Pair (m+1)) :
    insertAxis i (shared i p).1 (shared i p).2.1 = splice i.val p.1 p.2 := by
  have hi : splice i.val p.1 p.2 i = p.1 i := if_neg (lt_irrefl _)
  simpa only [hi] using Fin.insertNth_self_removeNth i (splice i.val p.1 p.2)

theorem shared_after (i : Fin (m+1)) (p : Pair (m+1)) :
    insertAxis i (shared i p).1 (shared i p).2.2 = splice (i.val+1) p.1 p.2 := by
  have he := (splice_update i p.1 p.2 (p.2 i)).2
  rw [Function.update_eq_self] at he
  exact (Fin.insertNth_removeNth i _ _).trans he.symm

theorem adjacent_nonnegative {f : Cube (m+1) Sphere → ℝ}
    (hf : SeparatelyAffine f) (heq : oneLoss f = normMean law f) (i : Fin (m+1)) :
    ∀ᵐ p ∂pairLaw (m+1),
      0 ≤ f (splice i.val p.1 p.2) * f (splice (i.val+1) p.1 p.2) := by
  filter_upwards [(shared_law i).quasiMeasurePreserving.ae (slice_pair hf heq i)] with p hp
  rwa [← shared_before i p,← shared_after i p]

/-- The finite chain is deterministic once every value is nonzero and
each adjacent pair has nonnegative product. -/
theorem pointwise_chain (f : Cube m Sphere → ℝ) (x y : Cube m Sphere)
    (hne : ∀ j ≤ m, f (splice j x y) ≠ 0)
    (hadj : ∀ i : Fin m, 0 ≤ f (splice i.val x y) * f (splice (i.val+1) x y)) :
    (∀ j ≤ m, 0 < f x * f (splice j x y)) ∧ 0 < f x * f y := by
  have h (j : ℕ) (hj : j ≤ m) : 0 < f x * f (splice j x y) := by
    induction j with
    | zero =>
      have h₀ := hne 0 (Nat.zero_le _)
      rw [splice_zero] at h₀ ⊢
      exact mul_self_pos.mpr h₀
    | succ j ih =>
      have hj' : j ≤ m := Nat.le_of_succ_le hj
      have hpos := lt_of_le_of_ne (hadj ⟨j,hj⟩)
        (mul_ne_zero (hne j hj') (hne (j+1) hj)).symm
      have hmul : 0 < (f x * f (splice (j+1) x y)) * (f (splice j x y))^2 := by
        convert mul_pos (ih hj') hpos using 1
        ring
      exact pos_of_mul_pos_left hmul (sq_nonneg _)
  exact ⟨h,by simpa only [splice_end] using h m le_rfl⟩

theorem simultaneous_nonzero {f : Cube m Sphere → ℝ} (hf : SeparatelyAffine f) (hne : f ≠ 0) :
    ∀ᵐ p ∂pairLaw m, ∀ j ≤ m, f (splice j p.1 p.2) ≠ 0 := by
  refine ae_all_iff.mpr fun j => ?_
  filter_upwards [(splice_law law j).quasiMeasurePreserving.ae (nonzero_ae hf hne)]
    with p hp using fun _ => hp

theorem sign_chain {f : Cube (m+1) Sphere → ℝ} (hf : SeparatelyAffine f) (hne : f ≠ 0)
    (heq : oneLoss f = normMean law f) :
    ∀ᵐ p ∂pairLaw (m+1),
      (∀ j ≤ m+1, 0 < f p.1 * f (splice j p.1 p.2)) ∧ 0 < f p.1 * f p.2 := by
  filter_upwards [simultaneous_nonzero hf hne,
    ae_all_iff.mpr (adjacent_nonnegative hf heq)] with p h₁ h₂
  exact pointwise_chain f p.1 p.2 h₁ h₂

end
end Paper.RouteSphere
