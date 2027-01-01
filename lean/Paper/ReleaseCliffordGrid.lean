import Paper.ReleaseCliffordConfidence
import Paper.NewResources

/-!
# SM S11. Simultaneous confidence on the two finite scans

The coordinates use the archived lists of sizes, rates and trial counts.
A joint experiment need only have the specified marginal law at each
coordinate. In particular, no independence across coordinates is used.
The confidence statements apply to sampled grid points. Log interpolation
between them is a separate operation on the empirical scores.
-/
set_option autoImplicit false

namespace Paper.ReleaseClifford.Grid

open Finset FinalLayer Paper.Circuit Paper.Empirical Paper.Empirical.Binary
open Paper.Empirical.QEC Paper.ObservableMean Paper.RouteClifford
open Paper.ReviewIterate.Crossing (grid trace axis locate)
open scoped Classical
noncomputable section

abbrev Cell := Σ g : Bool, Fin sizes.length × Fin (grid g).length

theorem cells : Fintype.card Cell = 152 := by
  rw [Fintype.card_sigma, Fintype.sum_bool]
  simp [sizes, Paper.ReviewIterate.Crossing.grid]

def size (c : Cell) := sizes.get c.2.1

def side (c : Cell) := (QEC.table (size c)).side

def trials (c : Cell) := (trace c.1 (size c)).trials

def readout (c : Cell) := axis (size c) ((grid c.1).get c.2.2)

def gate (c : Cell) := if c.1 then readout c else 0

theorem parameters (c : Cell) : gate c ∈ Set.Icc (0 : ℝ) (15/16) ∧
    readout c ∈ Set.Icc (0 : ℝ) (1/2) ∧ 0 < trials c ∧ 0 < side c := by
  have h : readout c ∈ Set.Icc (0 : ℝ) (1/2) :=
    (NewResources.admissible c.1 (size c) _ (List.get_mem _ c.2.2)).1
  refine ⟨?_,h,(locate c.1 (size c)).2.1,?_⟩
  · unfold gate
    split
    · exact ⟨h.1, h.2.trans (by norm_num)⟩
    · norm_num
  · unfold side
    cases size c <;> decide

variable (e : Fin 720 ≃ Generator.Action)

abbrev Batch (c : Cell) := Fin (trials c) → Trial (gates (side c) e)

def mass (c : Cell) : Batch e c → ℝ :=
  iid (trialWeight (gates (side c) e) (uniformIDs (side c)) (gate c) (readout c))

def score (C : Replay.Decoder) (c : Cell) (xs : Batch e c) : ℝ :=
  empirical (fun x => (trialCount (gates (side c) e) C 8 x : ℝ) / 2) xs

def physicalTV (c : Cell) : ℝ :=
  let G := signedGates (side c) e
  mean (uniformSigned (side c)) (fun i =>
    tv (target (gate c) (readout c) (G i)) (sampler (gate c) (readout c) 8 (G i)))

def bound (c : Cell) : ℝ :=
  mean (uniformSigned (side c)) (population (gate c) (readout c) 8 ∘ signedGates (side c) e)

/-- Independent trials within each cell, with arbitrary dependence between cells. -/
structure IsScan {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (draws : ∀ c, Ω → Batch e c) : Prop where
  nonneg : ∀ ω, 0 ≤ π ω
  normalized : ∑ ω, π ω = 1
  marginal : ∀ c (A : Batch e c → Prop),
    chance π (fun ω => A (draws c ω)) = chance (mass e c) A

private theorem product_marginal {J : Type} [Fintype J] [DecidableEq J]
    {B : J → Type} [∀ j, Fintype (B j)] (w : ∀ j, B j → ℝ)
    (hs : ∀ j, ∑ x, w j x = 1) (c : J) (A : B c → Prop) :
    chance (fun ω : ∀ d, B d => ∏ d, w d (ω d)) (fun ω => A (ω c)) = chance (w c) A := by
  let f (d : J) (x : B d) := if ∀ h : d = c, A (h ▸ x) then w d x else 0
  have hf (d : J) (hd : d ≠ c) (x : B d) : f d x = w d x :=
    if_pos (fun h => (hd h).elim)
  calc
    _ = ∑ ω : ∀ d, B d, ∏ d, f d (ω d) := by
      refine sum_congr rfl fun ω _ => ?_
      by_cases h : A (ω c)
      · rw [if_pos h]
        refine prod_congr rfl fun d _ => ?_
        by_cases hd : d = c
        · subst d
          simp [f,h]
        · exact (hf d hd _).symm
      · rw [if_neg h]
        exact (prod_eq_zero (mem_univ c) (by simp [f,h])).symm
    _ = ∏ d, ∑ x, f d x := (Fintype.prod_sum f).symm
    _ = chance (w c) A := by
      rw [prod_eq_single_of_mem c (mem_univ _) (fun d _ hd => by simp only [hf d hd, hs d])]
      simp [f,chance]

/-- One witness for the marginal assumptions is the product experiment.
No assumption on the decoder is needed to specify its law. -/
theorem product_scan :
    IsScan e (fun ω : ∀ c, Batch e c => ∏ c, mass e c (ω c)) (fun c ω => ω c) := by
  have hm (c : Cell) : (∀ x, 0 ≤ mass e c x) ∧ (∑ x, mass e c x) = 1 := by
    obtain ⟨hp,hq,_,_⟩ := parameters c
    have hn (i) : 0 ≤ uniformIDs (side c) i := iid_nonneg (fun _ => by norm_num) i
    have hs : ∑ i, uniformIDs (side c) i = 1 := by
      apply iid_sum
      norm_num
    obtain ⟨hn',hs'⟩ := trial_law (gates (side c) e) hn hs hp hq
    exact ⟨iid_nonneg hn', iid_sum hs' _⟩
  refine ⟨fun ω => prod_nonneg fun c _ => (hm c).1 (ω c), ?_, ?_⟩
  · rw [← Fintype.prod_sum (mass e)]
    exact prod_eq_one fun c _ => (hm c).2
  · exact product_marginal (mass e) (fun d => (hm d).2)

/-- The margin for a one-sided comparison to physical TV. -/
def radius (α : ℝ) (c : Cell) : ℝ :=
  Real.sqrt (Real.log (152 / α) / (2 * trials c))

/-- The two-sided margin for comparison to the population half-count
uses the full score range and splits the error probability between tails. -/
def scoreRadius (α : ℝ) (c : Cell) : ℝ :=
  (side c : ℝ)^2 / 2 * radius (α / 2) c

variable {e} {Ω : Type*} [Fintype Ω] {π : Ω → ℝ} {draws : ∀ c, Ω → Batch e c}
  {C : Replay.Decoder} {α : ℝ}

private theorem radius_exp (hα : α ∈ Set.Ioc (0 : ℝ) 1) (c : Cell) :
    Real.exp (-2 * trials c * (radius α c)^2) = α / 152 := by
  have ha := hα.1
  have ht : (0 : ℝ) < trials c := by exact_mod_cast (parameters c).2.2.1
  have hl : 0 ≤ Real.log (152 / α) :=
    Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith [hα.2]))
  have he : -2 * trials c * (radius α c)^2 = -Real.log (152 / α) := by
    rw [radius, Real.sq_sqrt (div_nonneg hl (by positivity))]
    field_simp
    ring
  rw [he, Real.exp_neg, Real.exp_log (by positivity), inv_div]

private theorem scan_union (h : IsScan e π draws) (A : ∀ c, Batch e c → Prop)
    (hA : ∀ c, chance (mass e c) (A c) ≤ α / 152) :
    chance π (fun ω => ∃ c, A c (draws c ω)) ≤ α := by
  have hu := cover h.nonneg (fun ω => ∃ c, A c (draws c ω))
    (fun c ω => A c (draws c ω)) (fun _ hx => hx)
  apply hu.trans
  calc
    _ ≤ ∑ _ : Cell, α / 152 :=
      sum_le_sum fun c _ => (h.marginal c (A c)).le.trans (hA c)
    _ = α := by rw [sum_const, card_univ, cells, nsmul_eq_mul]; norm_num; ring

private theorem marginal_mean {X : Type} [Fintype X] {μ : X → ℝ} {g : Ω → X}
    (h : ∀ A : X → Prop, chance π (fun ω => A (g ω)) = chance μ A) (f : X → ℝ) :
    mean π (f ∘ g) = mean μ f := by
  have he (x : X) : μ x = ∑ ω, if g ω = x then π ω else 0 := by
    simpa [chance] using (h (fun y => y = x)).symm
  unfold mean
  simp only [he, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Expected scores on the full scan are exactly the bounds on the
signed-circuit population, regardless of dependence between cells. -/
theorem unbiased (hC : Replay.Correct C) (h : IsScan e π draws) (c : Cell) :
    physicalTV e c ≤ bound e c ∧ mean π (score e C c ∘ draws c) = bound e c := by
  obtain ⟨hp,hq,hm,_⟩ := parameters c
  obtain ⟨hd,hb,_⟩ := signed_confidence (side c) e hC hp hq hm (le_refl (0 : ℝ))
  exact ⟨hd, (marginal_mean (h.marginal c) (score e C c)).trans hb⟩

/-- Probability that any of the 152 sampled points understates its
physical TV by the indicated margin. This allows data-dependent choice
of a grid point after inspecting both scans. -/
theorem physical_scan (hC : Replay.Correct C) (h : IsScan e π draws)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    chance π (fun ω => ∃ c, score e C c (draws c ω) + radius α c ≤ physicalTV e c) ≤ α := by
  refine scan_union h (fun c xs => score e C c xs + radius α c ≤ physicalTV e c) ?_
  intro c
  obtain ⟨hp,hq,hm,_⟩ := parameters c
  have hr : 0 ≤ radius α c := Real.sqrt_nonneg _
  exact (signed_confidence (side c) e hC hp hq hm hr).2.2.trans_eq (radius_exp hα c)

/-- A separate simultaneous guarantee for the estimator of the population
bound. It generally has a much larger margin than the physical TV bound. -/
theorem bound_scan (hC : Replay.Correct C) (h : IsScan e π draws)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    chance π (fun ω => ∃ c, scoreRadius α c ≤ |score e C c (draws c ω) - bound e c|) ≤ α := by
  refine scan_union h (fun c xs => scoreRadius α c ≤ |score e C c xs - bound e c|) ?_
  intro c
  obtain ⟨hp,hq,hm,hL⟩ := parameters c
  have hr : 0 ≤ scoreRadius α c := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  refine (signed_estimate hL e hC hp hq hm hr).trans_eq ?_
  have ha : α / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  rw [scoreRadius, mul_div_cancel_left₀ _ (by positivity), radius_exp ha]
  ring

/-- At a positive readout rate the estimate can fall below any positive
target, including the true mean TV whenever that mean is positive.
This uses the all-erasure event of the actual finite replay model. -/
theorem underestimate_iff (hC : Replay.Correct C) (h : IsScan e π draws)
    (c : Cell) (hq : 0 < readout c) (d : ℝ) :
    0 < chance π (fun ω => score e C c (draws c ω) < d) ↔ 0 < d := by
  constructor
  · intro hpos
    by_contra! hd
    have hn (ω : Ω) : ¬score e C c (draws c ω) < d := by
      apply not_lt.mpr
      apply hd.trans
      unfold score empirical
      exact div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)
    simp [chance,hn] at hpos
  · intro hd
    obtain ⟨hp,hq',hm,_⟩ := parameters c
    have hz := (signed_zero (side c) e hC hp hq' hm).1
    have hpz : 0 < chance π (fun ω => score e C c (draws c ω) = 0) := by
      rw [h.marginal c (fun xs => score e C c xs = 0)]
      exact lt_of_lt_of_le (by positivity) hz
    apply hpz.trans_le
    refine sum_le_sum fun ω _ => ?_
    by_cases hz' : score e C c (draws c ω) = 0
    · rw [if_pos hz', if_pos (hz'.trans_lt hd)]
    · rw [if_neg hz']
      exact ite_nonneg (h.nonneg ω) le_rfl

/-- A zero score is especially informative. With at least 512 trials per
cell, the probability of finding *any* zero score at a point whose mean
physical TV is at least 1/64 is below five percent for the entire scan. -/
theorem zero_scan (hC : Replay.Correct C) (h : IsScan e π draws) :
    chance π (fun ω => ∃ c, score e C c (draws c ω) = 0 ∧ 1 / 64 ≤ physicalTV e c) ≤ 1 / 20 := by
  refine scan_union h (fun c xs => score e C c xs = 0 ∧ 1 / 64 ≤ physicalTV e c) ?_
  intro c
  by_cases hd : 1 / 64 ≤ physicalTV e c
  · simp only [hd, and_true]
    obtain ⟨hp,hq,hm,_⟩ := parameters c
    have ht : 512 ≤ trials c := by
      unfold trials
      cases c.1 <;> cases size c <;> decide
    have h₀ : 0 ≤ 1 - physicalTV e c := by
      obtain ⟨hl,hu⟩ := signed_zero (side c) e hC hp hq Nat.one_pos
      have hn := hl.trans hu
      rw [pow_one, pow_one] at hn
      exact (pow_nonneg (mul_nonneg (by norm_num) hq.1) _).trans hn
    calc
      _ ≤ (1 - physicalTV e c)^(trials c) := (signed_zero (side c) e hC hp hq hm).2
      _ ≤ ((63 : ℝ) / 64)^(trials c) := pow_le_pow_left₀ h₀ (by linarith) _
      _ ≤ ((63 : ℝ) / 64)^512 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
      _ ≤ _ := by norm_num
  · norm_num [chance, hd]

end
end Paper.ReleaseClifford.Grid
