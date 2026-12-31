import Paper.ProtocolWeightScores

/-!
# arXiv SM S10. Exact per-mask XEB with two sampled strata

Take a cache of fault records drawn conditional on some fault. Records
in the known invisible set receive zero sampled weight because their
entire mass is accounted for analytically. On that analytic branch,
separate the empty mask and sample a second, independent list of nonempty
masks. On each remaining record draw an unconditional mask. The result
uses the exact sum over output strings for the selected mask. This is a
finite probability model for the two calibrated patch schedules.
-/

set_option autoImplicit false
namespace Paper.NewXeb

open Finset FinalLayer Paper.ObservableMean Paper.Empirical Paper.Empirical.Patch
open Paper.Empirical.Conditional Paper.Empirical.Calibration Paper.ProtocolWeight
open Paper.Circuit Paper.RouteEstimates Paper.RouteEstimates.Sycamore
noncomputable section

section TwoStrata

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (P : Plan X) (r : Y → ℝ) (e : Y) (f : X → Y → ℝ) {B N : ℕ}

/-- A realized score. Fault records indexed by the same list are never
redrawn to compensate for invisible records. The denominator stays B. -/
def estimate (t : Fin B → X) (u : Fin B → Y) (v : Fin N → Y) : ℝ :=
  (1 - P.α) * ((∑ j, if t j ∈ P.H then 0 else f (t j) (u j)) / B) +
  P.h * (r e * f P.z e + (1 - r e) * empirical (f P.z) v)

omit [DecidableEq Y] in
private theorem paired_masks (t : Fin B → X) (sr : ∑ y, r y = 1) :
    mean (iid r) (fun u : Fin B → Y =>
      (∑ j, if t j ∈ P.H then 0 else f (t j) (u j)) / B) =
      empirical (fun x => if x ∈ P.H then 0 else mean r (f x)) t := by
  have h (j : Fin B) :
      mean (iid r) (fun u : Fin B → Y =>
        if t j ∈ P.H then 0 else f (t j) (u j)) =
      if t j ∈ P.H then 0 else mean r (f (t j)) := by
    split
    · rename_i hj
      simp [hj, mean]
    · rename_i hj
      simpa only [if_neg hj] using iid_coordinate sr (f (t j)) j
  conv_lhs =>
    simp only [mean, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
  exact congrArg (fun x : ℝ => x / B) (sum_congr rfl fun j _ => h j)

/-- The clear branch integrates all known invisible faults. Each mask on
this branch is drawn conditional on being nonempty. -/
theorem two_strata (hr : ∀ y, 0 ≤ r y) (sr : ∑ y, r y = 1) (he : r e < 1)
    (hB : 0 < B) (hN : 0 < N) (hf : ∀ x ∈ P.H, f x = f P.z) :
    mean (P.cache B) (fun t =>
      mean (iid r) (fun u : Fin B → Y =>
        mean (iid (except r e)) (fun v : Fin N → Y => estimate P r e f t u v))) =
      mean P.p (fun x => mean r (f x)) := by
  rw [← P.unbiased hB (fun x => mean r (f x)) (fun x hx => congrArg (mean r) (hf x hx))]
  refine congrArg (mean (P.cache B)) (funext fun t => ?_)
  rw [P.filtered t (fun x => mean r (f x))]
  have h (u : Fin B → Y) :
      mean (iid (except r e)) (fun v : Fin N → Y => estimate P r e f t u v) =
        P.h * mean r (f P.z) +
        (1 - P.α) * ((∑ j, if t j ∈ P.H then 0 else f (t j) (u j)) / B) := by
    unfold estimate
    rw [affine_mean (iid_sum (except_sum sr he) N), weighted_batch hr sr e he _ hN, add_comm]
  simp_rw [h]
  rw [affine_mean (iid_sum sr B), paired_masks P r f t sr]

end TwoStrata

section Calibrated

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {L : ℕ} (M : Device A) (G : Schedule A M.layer V) (loc : V ↪ Site L) (w : ℕ)
  (γ q : V → ℝ) (d : Fin 41)

/-- Compute the whole linear score, including its additive constant,
by summing over the noisy completed outcomes for a given mask. -/
def exact_score (x : ∀ i, A i) (S : Finset V) : ℝ :=
  let p := ideal (born G) M.z d
  let P := born G d (portion (through M.layer d) x)
  let Q := push (proposal P loc (univ \ S) w) (fill q S)
  ∑ y, Q y * ((2 : ℝ) ^ Fintype.card V * p y - 1)

omit [DecidableEq I] [∀ i, DecidableEq (A i)] in
private theorem exact_score_mean (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1) (x : ∀ i, A i) :
    mean (weight γ) (exact_score M G loc w q d x) =
      score (Fintype.card V) (ideal (born G) M.z d) (M.kernel G loc w γ q x d) := by
  let P := born G d (portion (through M.layer d) x)
  let Q := fun S : Finset V => push (proposal P loc (univ \ S) w) (fill q S)
  have s (S) : ∑ y, Q S y = 1 := by
    unfold Q push
    rw [sum_comm]
    simp only [← mul_sum, (fill_stochastic hq S).2, mul_one]
    exact proposal_sum (bornProb_nonneg _) (born_sum G _ _) loc _ w
  change _ = score _ _ (push (weight γ) Q)
  rw [score_mix (weight_sum γ)]
  exact congrArg (mean (weight γ)) (funext fun S =>
    (exact_average _ _ (Q S) (s S)).symm)

/-- SM 2931–2947. Both of the reported designs recover the patch's XEB
mean with site-dependent mask rates and fill biases. Here B counts
conditional fault records and N counts nonempty readout-only masks.
The at-least-one-fault and nonempty-mask events need positive mass.
The theorem concerns the expectation of the specified estimator. -/
theorem calibrated_xeb {B N : ℕ}
    (design : (w = 3 ∧ B = 256 ∧ N = 96) ∨ (w = 6 ∧ B = 8 ∧ N = 10))
    (hγ : ∀ i, γ i ∈ Set.Icc (0:ℝ) 1) (hmask : weight γ ∅ < 1)
    (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (hG : M.TerminalZ G) (hd : d ≤ M.depth) :
    mean (M.plan.cache B) (fun t =>
      mean (iid (weight γ)) (fun u : Fin B → Finset V =>
        mean (iid (except (weight γ) ∅)) (fun v : Fin N → Finset V =>
          estimate M.plan (weight γ) ∅ (exact_score M G loc w q d) t u v))) =
      M.targetXEB G loc w γ q d := by
  have hi (x : ∀ i, A i) (hx : x ∈ M.plan.H) :
      exact_score M G loc w q d x = exact_score M G loc w q d M.plan.z := by
    funext S
    unfold exact_score
    rw [M.invisible G hG hd hx]
    rfl
  have hB : 0 < B := by omega
  have hN : 0 < N := by omega
  rw [two_strata M.plan _ _ _ (weight_nonneg hγ) (weight_sum γ) hmask hB hN hi]
  simp_rw [exact_score_mean M G loc w γ q d hq]
  have sp : ∑ x, product (portion (through M.layer d) M.p) x = 1 :=
    sum_product fun i => M.total i
  rw [Device.targetXEB, score_mix sp]
  exact prefix_mean M.p M.total (through M.layer d) fun u =>
    score (Fintype.card V) (ideal (born G) M.z d) (M.observed G loc w γ q d u)

end Calibrated
end
end Paper.NewXeb
