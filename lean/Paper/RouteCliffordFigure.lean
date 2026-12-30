import Paper.RouteCliffordSampling

/-!
# Figure 4b. The ideal random-ID experiment and the archived crossing

The ideal experiment draws an independent uniform unsigned action at
each gate. The finite-sample comparisons below take the archived integer
summaries as data and make no randomness assumption.
-/

set_option autoImplicit false

namespace Paper.RouteClifford

open Finset FinalLayer Paper.Circuit Paper.Empirical Paper.Empirical.Binary
open Paper.ObservableMean
noncomputable section

variable {L m : ℕ}

abbrev GateIDs (L : ℕ) := Fin (circuitEdges L 10).length → Fin 720

theorem numbering_exists : Nonempty (Fin 720 ≃ Generator.Action) := by
  classical
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Generator.action_count]

def uniformIDs (L : ℕ) (ids : GateIDs L) : ℝ :=
  iid (fun _ : Fin 720 => (1 : ℝ) / 720) ids

def gates (L : ℕ) (e : Fin 720 ≃ Generator.Action) (ids : GateIDs L) :=
  lattice (L := L) (d := 10) (fun j => representative (e (ids j)))
    (fun _ => representative_clifford _)

/-- The expected upper bound uses a fresh reset history and mask for
each depth-ten circuit. No specific numbering of the 720 IDs is needed. -/
theorem figure_batch (L : ℕ) (e : Fin 720 ≃ Generator.Action)
    {C : Replay.Decoder} (hC : Replay.Correct C) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) (15/16)) (hq : q ∈ Set.Icc (0 : ℝ) (1/2))
    (hm : 0 < m) :
    let G := gates L e
    let μ := uniformIDs L
    let k := trialCount G C 8
    let ν := trialWeight G μ p q
    let draws : (Fin m → Trial G) → ℝ := iid ν
    let exactMean := mean draws (empirical (violation ∘ k))
    let plotted := mean draws (empirical (fun x => (k x : ℝ) / 2))
    ((∀ x, 0 ≤ ν x) ∧ (∑ x, ν x) = 1) ∧
      mean μ (fun i => tv (target p q (G i)) (sampler p q 8 (G i))) ≤ exactMean ∧
      exactMean ≤ plotted ∧ plotted = mean μ (population p q 8 ∘ G) := by
  have hn (i) : 0 ≤ uniformIDs L i := iid_nonneg (fun _ => by norm_num) i
  have hs : ∑ i, uniformIDs L i = 1 := by
    apply iid_sum
    norm_num
  exact ⟨trial_law _ hn hs hp hq, batch _ hn hs hC hp hq _ hm⟩

private theorem local_interval (k : ℕ) :
    (if 0 < k then (1 : ℝ) else 0) ≤ 2 * violation k ∧
    4 * violation k ≤ (k : ℝ) + (if 0 < k then 1 else 0) := by
  by_cases hk : k ≤ 2
  · interval_cases k <;> norm_num [violation]
  have h := violation_dichotomy k
  rw [if_neg (show k ≠ 0 by omega)] at h
  have ht : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  rw [if_pos (show 0 < k by omega)]
  constructor <;> linarith [h.1, h.2]

/-- Total half-error count and number of nonzero draws bound the exact
retained empirical mean even without a histogram of the individual counts. -/
theorem empirical_interval (k : Fin m → ℕ) :
    let z := (univ.filter fun i => 0 < k i).card
    let n := ∑ i, k i
    (z : ℝ) / (2*m) ≤ empirical violation k ∧
      empirical violation k ≤ ((n : ℝ) + z) / (4*m) := by
  intro z n
  have hz : (∑ i, if 0 < k i then (1 : ℝ) else 0) = z := by
    rw [← sum_filter]
    simp [z]
  have hl := sum_le_sum (s := univ) fun i _ => (local_interval (k i)).1
  have hu := sum_le_sum (s := univ) fun i _ => (local_interval (k i)).2
  rw [hz, ← mul_sum] at hl
  rw [← mul_sum, sum_add_distrib, hz, ← Nat.cast_sum] at hu
  rw [empirical, ← div_div, ← div_div]
  unfold n
  exact ⟨div_le_div_of_nonneg_right (by linarith only [hl]) (by positivity),
    div_le_div_of_nonneg_right (by linarith only [hu]) (by positivity)⟩

/-- At L = 16 and joint physical rate 1/1024, the archived count data put
the exact retained empirical TV below 0.1 while the plotted mean exceeds it.
This comparison does not infer a population crossing from a finite batch. -/
theorem crossing_gap (k : Fin 2048 → ℕ) (hn : (∑ i, k i) = 446)
    (hz : (univ.filter fun i => 0 < k i).card = 359) :
    empirical violation k ≤ (805 : ℝ) / 8192 ∧
      (805 : ℝ) / 8192 < 1 / 10 ∧
      (1 : ℝ) / 10 < empirical (fun t : ℕ => (t : ℝ) / 2) k := by
  have hu := (empirical_interval k).2
  rw [hn, hz] at hu
  have he := (integer_statistics id k (by decide)).1
  simp only [id_eq, hn] at he
  rw [he]
  norm_num at hu ⊢
  exact hu

end
end Paper.RouteClifford
