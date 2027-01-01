import Paper.EmpiricalWeakTail

/-!
# SM S9. Summation over empty and single-site masks

The first order calculation uses the exact binomial probabilities of
these masks. Every singleton collapse is a two-term marginal. The
uncomputed probability mass has no implicit renormalization.
-/

set_option autoImplicit false
namespace Paper.Empirical.Calibration

open Paper.Circuit (Site)
open Finset FinalLayer Paper.Sampler Paper.ObservableMean Paper.Empirical.Patch
noncomputable section

variable {X : Type} [DecidableEq X] [Fintype X] {L : ℕ}

theorem singleton_marginal (P : (X → Bool) → ℝ) (i : X)
    (z : ↥(univ \ {i}) → Bool) :
    let x := pad (univ \ {i}) z
    marginalDist P (univ \ {i}) z =
      P (Function.update x i false) + P (Function.update x i true) := by
  intro x
  let y := fun b => Function.update x i b
  have hy (b : Bool) : agreeOn (univ \ {i}) x (y b) := by
    intro j hj
    have h : j ≠ i := fun e => (mem_sdiff.mp hj).2 (mem_singleton.mpr e)
    exact Function.update_of_ne h _ _
  have hd : y false ≠ y true := by
    intro h
    have hx := congrFun h i
    simp [y] at hx
  have he : univ.filter (agreeOn (univ \ {i}) x) = {y false,y true} := by
    ext u
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro hu
      have eq : u = y (u i) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [y]
        rw [show y (u i) j = x j from Function.update_of_ne h _ _]
        exact hu j (by simp [h])
      cases h : u i
      · exact Or.inl (h ▸ eq)
      · exact Or.inr (h ▸ eq)
    · rintro (rfl|rfl) <;> exact hy _
  change (∑ u ∈ univ.filter (agreeOn (univ \ {i}) x), P u) = P (y false) + P (y true)
  rw [he,sum_pair hd]

theorem small_one (X : Type) [DecidableEq X] [Fintype X] :
    small X 1 = insert ∅ ((univ : Finset X).powersetCard 1) := by
  ext S
  simp only [small,mem_filter,mem_univ,true_and,mem_insert,mem_powersetCard,
    subset_univ,← card_eq_zero]
  omega

theorem singleton_sum (δ : ℝ) (f : Finset X → ℝ) :
    (∑ S ∈ small X 1, weight (fun _ => δ) S * f S) =
      (1-δ)^Fintype.card X * f ∅ +
        δ*(1-δ)^(Fintype.card X-1) * ∑ i, f {i} := by
  rw [small_one,sum_insert (by simp),powersetCard_one,sum_map,mul_sum]
  simp [constant_weight]

/-- The retained score is always taken against the corresponding
marginal of the original ideal patch distribution. -/
def proposalScore (P : (X → Bool) → ℝ) (e : X ↪ Site L) (w : ℕ) (S : Finset X) : ℝ :=
  score (univ \ S).card (marginalDist P (univ \ S)) (proposal P e (univ \ S) w)

def fairProposal (δ : ℝ) (P : (X → Bool) → ℝ) (e : X ↪ Site L) (w : ℕ) :=
  push (weight (fun _ : X => δ)) (fun S =>
    push (proposal P e (univ \ S) w) (fill (fun _ => 1/2) S))

theorem singleton_interval {δ u : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    {P : (X → Bool) → ℝ} (hp : ∀ x, P x ∈ Set.Icc (0 : ℝ) u) (hs : ∑ x, P x = 1)
    (e : X ↪ Site L) (w : ℕ) :
    let n := Fintype.card X
    let approx := (1-δ)^n * proposalScore P e w ∅ +
      δ*(1-δ)^(n-1) * ∑ i, proposalScore P e w {i}
    score n P (fairProposal δ P e w) - approx ∈
      Set.Icc (-(many δ n)) (many δ n * (2^n * u - 1)) := by
  have h := tail_score (γ := fun _ : X => δ) (fun _ => hδ) hp
    (fun S => proposal P e (univ \ S) w)
    (fun S => proposal_nonneg (fun x => (hp x).1) e _ _)
    (fun S => proposal_sum (fun x => (hp x).1) hs e _ _) (small X 1)
  dsimp only at h
  rw [two_mass,singleton_sum] at h
  exact h

end
end Paper.Empirical.Calibration
