import Paper.CycleCircuitLightCone
import Paper.CycleCircuitTable
import Paper.EmpiricalWindow
import Paper.SquareFarProduct

/-!
# Main proof outline. Marginals, a bit reveal and separation

The numerator identity is cross-multiplied to cover null records. The
Walsh formulas concern the actual Born law and its restriction to any
chosen subset. Product factorization uses the deterministically separated
backward cones of the physical layers.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Outline

open FinalLayer Finset Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.CycleCircuit.Reveal Paper.Empirical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem mass_one {p : (V → Bool) → ℝ} (hp : ∀ y, 0 ≤ p y)
    (F : Finset V) (i : V) (x : V → Bool) :
    marginalOn p F x * condBitOn p F i x true =
      ∑ y ∈ univ.filter (fun y => agreeOn F x y ∧ y i = true), p y := by
  have h := bit_centered p hp F i x
  simp only [mul_sub,sum_sub_distrib,← sum_mul,oneBit,mul_ite,mul_one,mul_zero,
    ← sum_filter,filter_filter] at h
  exact (sub_eq_zero.mp h).symm

theorem bit_reveal {p : (V → Bool) → ℝ} (hp : ∀ y, 0 ≤ p y)
    (F : Finset V) (i j : V) (x : V → Bool) :
    marginalOn p (insert j F) x * marginalOn p F x *
      (condBitOn p (insert j F) i x true - condBitOn p F i x true) =
    joint p F i j x true (x j) * marginalOn p F x -
      (∑ y ∈ univ.filter (fun y => agreeOn F x y ∧ y i = true), p y) *
      (∑ y ∈ univ.filter (fun y => agreeOn F x y ∧ y j = x j), p y) := by
  rw [← inserted_entry,← mass_one hp,← mass_one hp, joint_column p F i j,
    ← inserted_mass p F i j x]
  ring

theorem bit_determinant {p : (V → Bool) → ℝ} (hp : ∀ y, 0 ≤ p y)
    (F : Finset V) (i j : V) (x : V → Bool) :
    marginalOn p (insert j F) x * marginalOn p F x *
      (condBitOn p (insert j F) i x true - condBitOn p F i x true) =
      (if x j then 1 else -1) * determinant (joint p F i j x) := by
  rw [bit_reveal hp,numerator]

omit [DecidableEq V] [Fintype V] in
theorem character_exponent (x : V → Bool) (A : Finset V) :
    character x A = (-1:ℝ) ^ (∑ i ∈ A, (x i).toNat) := by
  have e (i : V) : signBit (x i) = (-1:ℝ) ^ (x i).toNat := by
    cases h : x i <;> simp [signBit]
  simp only [character,e,Finset.prod_pow_eq_pow_sum]

theorem walsh_probability (ψ : State V) (x : V → Bool) :
    bornProb ψ x = ((2:ℝ)^Fintype.card V)⁻¹ *
      ∑ A : Finset V, (innerState ψ (applyZ A ψ)).re * (-1:ℝ)^(∑ i ∈ A, (x i).toNat) := by
  simp_rw [← character_exponent,← walsh_bornProb_eq_expectZ]
  change _ = _ * ∑ A, signedWalsh (bornProb ψ) x A
  rw [walsh_invert,inv_mul_cancel_left₀ (by positivity)]

theorem walsh_restriction (ψ : State V) (T : Finset V) (x : ↥T → Bool) :
    marginalDist (bornProb ψ) T x =
      ((2:ℝ)^T.card)⁻¹ * ∑ A : Finset ↥T,
        (innerState ψ (applyZ (A.image Subtype.val) ψ)).re * character x A := by
  simp_rw [← walsh_bornProb_eq_expectZ,← SquareFar.walsh_marginal]
  change _ = _ * ∑ A, signedWalsh (marginalDist (bornProb ψ) T) x A
  rw [walsh_invert,Fintype.card_coe,inv_mul_cancel_left₀ (by positivity)]

theorem separated {σ : ℕ → Fin 4} {L d : ℕ} (U : Gates σ L d)
    (J : Finset (Site L)) (hj : SquareFar.Separated d J) (x : ↥J → Bool) :
    marginalDist (born σ L d U) J x =
      ∏ i : ↥J, SquareFar.single (born σ L d U) i.val (x i) := by
  refine SquareFar.marginal_of_moments (born_sum _ _ _ _) _ ?_ x
  intro A ha
  induction A using Finset.induction_on with
  | empty => simp [walsh,character,born_sum]
  | @insert i A hi ih =>
    obtain ⟨hiJ,hA⟩ := insert_subset_iff.mp ha
    rw [prod_insert hi,← ih hA,show insert i A = {i} ∪ A by ext; simp]
    apply light_cone_factorization
    intro j hj' k hk
    obtain rfl := mem_singleton.mp hj'
    exact hj _ hiJ _ (hA hk) (fun e => hi (e ▸ hk))

end
end Paper.ReviewIterate.Outline
