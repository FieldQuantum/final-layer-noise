import Paper.EmpiricalWeakCollisionScore

/-!
# SM S9. Collision intervals after exact singleton summation

The error uses the full probability mass of all uncomputed masks.
When the whole patch fits in the window, the upper score is exactly
the ideal self-score. With one extra row the extra factor depends
only on the number of sites in that last row.
-/

set_option autoImplicit false
namespace Paper.Empirical.Calibration.Collision

open Finset Paper.Sampler Paper.ObservableMean Paper.Empirical.Patch
open Paper.Circuit (Site)
noncomputable section

variable {X : Type} [DecidableEq X] [Fintype X] {L : ℕ}
variable {P : (X → Bool) → ℝ} {δ : ℝ}

theorem tail_interval (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (P : (X → Bool) → ℝ) (e : X ↪ Site L) (w : ℕ) (u : ℝ)
    (hb : ∀ S, proposalScore P e w S ∈ Set.Icc (-1 : ℝ) u)
    (A : Finset (Finset X)) :
    let r := 1 - ∑ S ∈ A, weight (fun _ : X => δ) S
    let approx := ∑ S ∈ A, weight (fun _ => δ) S * proposalScore P e w S
    score (Fintype.card X) P (fairProposal δ P e w) - approx ∈ Set.Icc (-r) (r * u) := by
  intro r approx
  have hr : r = ∑ S ∈ univ \ A, weight (fun _ : X => δ) S := by
    rw [sum_sdiff_eq_sub (subset_univ A),weight_sum]
  have hn := weight_nonneg (γ := fun _ : X => δ) (fun _ => hδ)
  rw [fairProposal,score_mix (weight_sum _),mean,hr]
  simp_rw [fair_score]
  change (∑ S, weight (fun _ : X => δ) S * proposalScore P e w S) - approx ∈ _
  rw [← sum_sdiff_eq_sub (subset_univ A)]
  constructor
  · rw [← sum_neg_distrib]
    exact sum_le_sum fun S _ => by
      simpa using mul_le_mul_of_nonneg_left (hb S).1 (hn S)
  · rw [sum_mul]
    exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hb S).2 (hn S)

theorem singleton_of_bounds (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (P : (X → Bool) → ℝ) (e : X ↪ Site L) (w : ℕ) (u : ℝ)
    (hb : ∀ S, proposalScore P e w S ∈ Set.Icc (-1 : ℝ) u) :
    let n := Fintype.card X
    let approx := (1-δ)^n * proposalScore P e w ∅ +
      δ*(1-δ)^(n-1) * ∑ i, proposalScore P e w {i}
    score n P (fairProposal δ P e w) - approx ∈
      Set.Icc (-(many δ n)) (many δ n * u) := by
  have h := tail_interval hδ P e w u hb (small X 1)
  dsimp only at h
  rw [two_mass,singleton_sum] at h
  exact h

/-- Every patch in rows r through r+w+1 is covered, even if some rows
are empty or the mask removes all qubits in an extreme row. -/
theorem singleton_interval_collision (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (r w : ℕ)
    (hRows : ∀ i, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) :
    let n := Fintype.card X
    let approx := (1-δ)^n * proposalScore P e w ∅ +
      δ*(1-δ)^(n-1) * ∑ i, proposalScore P e w {i}
    score n P (fairProposal δ P e w) - approx ∈
      Set.Icc (-(many δ n)) (many δ n * upper P (lastCount e univ r w)) :=
  singleton_of_bounds hδ P e w _ (mask_interval hp hs e r w hRows)

/-- Explicit last-row form when the two extreme rows are represented. -/
theorem singleton_interval_last (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (r w : ℕ)
    (hRows : ∀ i, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1)
    (h₀ : ∃ i, (e i).1.val = r) (h₁ : ∃ j, (e j).1.val = r+w+1) :
    let n := Fintype.card X
    let approx := (1-δ)^n * proposalScore P e w ∅ +
      δ*(1-δ)^(n-1) * ∑ i, proposalScore P e w {i}
    let c := (last e univ r w).card
    score n P (fairProposal δ P e w) - approx ∈
      Set.Icc (-(many δ n)) (many δ n * ((1+2^c)/2 * (1+score n P P) - 1)) := by
  have h := singleton_interval_collision hδ hp hs e r w hRows
  rw [span_count e univ r w (fun i _ => hRows i) (by simpa using h₀) (by simpa using h₁)] at h
  exact h

/-- A patch that fits in the window needs no choice of a starting row. -/
theorem singleton_interval_full (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (w : ℕ) (hf : full e univ w) :
    let n := Fintype.card X
    let approx := (1-δ)^n * proposalScore P e w ∅ +
      δ*(1-δ)^(n-1) * ∑ i, proposalScore P e w {i}
    score n P (fairProposal δ P e w) - approx ∈
      Set.Icc (-(many δ n)) (many δ n * score n P P) :=
  singleton_of_bounds hδ P e w _ (mask_full hp hs e w hf)

end
end Paper.Empirical.Calibration.Collision
