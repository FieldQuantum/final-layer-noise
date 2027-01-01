import Paper.RouteEstimatesReplay

/-!
# SM S9. Conditioning at forty cycles and observing shorter prefixes

The single-qubit layers have even indices from zero through eighty.
A depth d run keeps layers zero through 2d. Each location may have its
own fault alphabet. A cached path has at least one fault in the whole
circuit. Its restriction can still be clear at an earlier depth.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

def through (layer : I → Fin 81) (d : Fin 41) : Finset I :=
  univ.filter fun i => (layer i).val < 2*d.val+1

omit [DecidableEq I] in
theorem through_forty (layer : I → Fin 81) : through layer 40 = univ := by
  ext i
  exact ⟨fun _ => mem_univ _,fun _ => mem_filter.mpr ⟨mem_univ _,(layer i).isLt⟩⟩

omit [DecidableEq I] in
theorem through_mono (layer : I → Fin 81) {d e : Fin 41} (h : d ≤ e) :
    through layer d ⊆ through layer e := by
  intro i hi
  have := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

omit [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem reuse (layer : I → Fin 81) {d e : Fin 41} (h : d ≤ e)
    (x : ∀ i, A i) (i : ↥(through layer d)) :
    portion (through layer d) x i =
      portion (through layer e) x ⟨i,through_mono layer h i.property⟩ := rfl

variable {w : ∀ i, A i → ℝ} {z : ∀ i, A i}

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [DecidableEq I] in
theorem nonneg_product (hw : ∀ i x, 0 ≤ w i x) (x : ∀ i, A i) :
    0 ≤ product w x := prod_nonneg fun i _ => hw i _

omit [∀ i, DecidableEq (A i)] in
theorem sum_product (sw : ∀ i, ∑ x, w i x = 1) :
    ∑ x, product w x = 1 := patch_normalized _ sw

omit [DecidableEq I] [∀ i, Fintype (A i)] in
theorem four_faults (r : Fin 4 → ∀ i, A i) (h : iid (except (product w) z) r ≠ 0) :
    ∀ j, ∃ i, r j i ≠ z i := by
  intro j
  refine Function.ne_iff.mp (fun hj => h ?_)
  rw [iid]
  exact prod_eq_zero (mem_univ j) (by rw [except,if_pos hj])

/-- Conditional probability that the earlier circuit contains no fault.
The denominator is the probability of a fault in the longest circuit. -/
theorem clear_prefix (hw : ∀ i x, 0 ≤ w i x) (sw : ∀ i, ∑ x, w i x = 1)
    (hz : product w z < 1) (T : Finset I) :
    mean (except (product w) z)
        (fun x => if portion T x = portion T z then 1 else 0) =
      (product (portion T w) (portion T z) - product w z) / (1-product w z) := by
  have h := weighted_prefix w hw sw z T (fun v => if v = portion T z then 1 else 0)
  have he : mean (product (portion T w)) (fun v => if v = portion T z then 1 else 0) =
      product (portion T w) (portion T z) := by simp [mean]
  rw [he,if_pos rfl,mul_one] at h
  apply (eq_div_iff (sub_pos.mpr hz).ne').mpr
  linarith only [h]

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] {m : D → ℕ}
  {T : D → Finset I} {Q : ∀ d, (∀ i : ↥(T d), A i) → Y → ℝ}

/-- The same full record is read at each of the requested depth cuts. -/
def atDepth (T : D → Finset I) (Q : ∀ d, (∀ i : ↥(T d), A i) → Y → ℝ)
    (x : ∀ i, A i) (d : D) := Q d (portion (T d) x)

omit [DecidableEq D] [Fintype D] [∀ i, DecidableEq (A i)] in
theorem projected_mean (sw : ∀ i, ∑ x, w i x = 1) (d : D) (f : Y → ℝ) :
    mean (product w) (fun x => mean (atDepth T Q x d) f) =
      mean (product (portion (T d) w)) (fun u => mean (Q d u) f) :=
  prefix_mean w sw (T d) (fun u => mean (Q d u) f)

/-- Both sampling schemes recover the unconditional prefix law. In
particular the weight on the clear branch is the same at all depths. -/
theorem four_prefix (hw : ∀ i x, 0 ≤ w i x) (sw : ∀ i, ∑ x, w i x = 1)
    (hz : product w z < 1) (sQ : ∀ d u, ∑ y, Q d u y = 1)
    (d : D) (hm : 0 < m d) (f : Y → ℝ) :
    let μ := mean (product (portion (T d) w)) (fun u => mean (Q d u) f)
    mean (paths (product w) z m (atDepth T Q)) (statistic (product w) z m d f) = μ ∧
    mean (replayLaw (product w) z m (atDepth T Q)) (replayStat m d f) = μ := by
  have sk (x : ∀ i, A i) (d : D) : ∑ y, atDepth T Q x d y = 1 := sQ _ _
  exact ⟨(paths_mean (nonneg_product hw) (sum_product sw) hz sk d hm f).trans
    (projected_mean sw d f), (replay_mean (nonneg_product hw) (sum_product sw) hz sk d hm f).trans
    (projected_mean sw d f)⟩

/-- When output streams at different depths are conditionally independent,
their covariance comes entirely from the four shared records. -/
theorem prefix_covariance (sw : ∀ i, ∑ x, w i x = 1)
    (hz : product w z < 1) (sQ : ∀ d u, ∑ y, Q d u y = 1)
    {d e : D} (hne : d ≠ e) (hd : 0 < m d) (he : 0 < m e) (f g : Y → ℝ) :
    let v := (1-product w z)^2 / 4 * covariance (except (product w) z)
      (fun x => mean (Q d (portion (T d) x)) f) (fun x => mean (Q e (portion (T e) x)) g)
    covariance (paths (product w) z m (atDepth T Q))
      (statistic (product w) z m d f) (statistic (product w) z m e g) = v ∧
    covariance (replayLaw (product w) z m (atDepth T Q)) (replayStat m d f) (replayStat m e g) =
      v := by
  have sk (x : ∀ i, A i) (d : D) : ∑ y, atDepth T Q x d y = 1 := sQ _ _
  exact ⟨paths_covariance (sum_product sw) hz sk hne hd he f g,
    replay_covariance (sum_product sw) hz sk hne hd he f g⟩

end
end Paper.RouteEstimates
