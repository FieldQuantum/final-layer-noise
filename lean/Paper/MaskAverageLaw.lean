import Paper.MaskAverageUniform
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Exact counting laws for the auxiliary masks of SM S4

Arbitrary functions can test the selected representatives. Conditioning is expressed as a joint-mass
identity, so the zero-probability patterns cause no exception. The law
of the number of successful rows is given in binomial coefficients.
-/

set_option autoImplicit false

namespace Paper.MaskAverage
open Finset FinalLayer Paper.SingleSiteConcrete Paper.BandFlags
noncomputable section

variable {b N : ℕ}

theorem trials_binomial (p : ℝ) (b : ℕ) (g : ℕ → ℝ) :
    trials p b g =
      ∑ k ∈ range (b+1), (b.choose k : ℝ) * p^k * (1-p)^(b-k) * g k := by
  let rep := fun z : Fin b × Fin 1 => z.1
  have hi : Function.Injective rep := fun _ _ h => Prod.ext h (Subsingleton.elim _ _)
  have he (S : Finset (Fin b)) : succRows (flags rep S) = S := by
    ext i
    simp [succRows,flags,rep]
  have ht := maskWeight_succRows_eq_trials p rep hi g
  simp only [he,pow_one,sub_sub_cancel] at ht
  rw [← ht,← powerset_univ]
  let f := fun k : ℕ => p^k * (1-p)^(b-k) * g k
  have hlen : (univ : Finset (Fin b)).card = b := by simp
  simp only [maskWeight,card_sdiff (subset_univ _),hlen]
  change (∑ S ∈ (univ : Finset (Fin b)).powerset, f S.card) = _
  rw [sum_powerset,hlen]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_powersetCard _ _ f,nsmul_eq_mul,hlen]
  unfold f
  ring

theorem successful_rows {V : Type} [DecidableEq V] [Fintype V] (γ : ℝ)
    (rep : Fin b × Fin N → V) (hi : Function.Injective rep) (k : ℕ) :
    let p := 1 - (1 - γ)^N
    (∑ S : Finset V, if (succRows (flags rep S)).card = k then maskWeight γ S else 0) =
      (b.choose k : ℝ) * p^k * (1-p)^(b-k) := by
  intro p
  have ht := maskWeight_succRows_eq_trials γ rep hi (fun j => if j = k then 1 else 0)
  rw [trials_binomial] at ht
  simp only [mul_ite,mul_one,mul_zero] at ht
  rw [ht]
  by_cases hk : k ≤ b
  · simp [Nat.lt_succ_of_le hk,p]
  · simp [hk,p,Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

variable {V : Type} [DecidableEq V] {j : ℕ}

/-- The flag event and any subfamily of distinct representative positions
have product law. The selector may depend on the fixed pattern. -/
theorem selected_joint_law (γ : ℝ) (Y : Finset V)
    (blk : Fin b × Fin N → Finset V) (hsub : ∀ p, blk p ⊆ Y)
    (hd : ∀ p q, p ≠ q → Disjoint (blk p) (blk q)) (hn : ∀ p, (blk p).Nonempty)
    (pat : Fin b × Fin N → Bool) (pick : Fin j → Fin b × Fin N) (hi : Function.Injective pick)
    (F : (∀ i, ↥(blk (pick i))) → ℝ) :
    (∑ r : ∀ p, ↥(blk p), ∑ S ∈ Y.powerset,
      if flags (fun p => (r p).val) S = pat then maskWeightOn Y γ S * F (fun i => r (pick i))
      else 0) / Fintype.card (∀ p, ↥(blk p)) =
        patternWeight γ pat * ((∑ t, F t) / ∏ i, ((blk (pick i)).card : ℝ)) := by
  let A := fun p => ↥(blk p)
  have hrow (r : ∀ p, A p) :
      (∑ S ∈ Y.powerset,
        if flags (fun p => (r p).val) S = pat then maskWeightOn Y γ S * F (fun i => r (pick i))
        else 0) = patternWeight γ pat * F (fun i => r (pick i)) := by
    have hinj : Function.Injective (fun p => (r p).val) := by
      intro p q he
      change (r p).val = (r q).val at he
      by_contra hpq
      exact disjoint_left.mp (hd _ _ hpq) (r p).property (he.symm ▸ (r q).property)
    have h := maskWeightOn_flags γ Y (fun p => (r p).val)
      (fun p => hsub p (r p).property) hinj
      (fun pat' => if pat' = pat then F (fun i => r (pick i)) else 0)
    simpa only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true] using h
  rw [sum_congr rfl (fun r _ => hrow r),← mul_sum,mul_div_assoc]
  refine congrArg (patternWeight γ pat * ·)
    ((restrict_uniform A (fun p => (hn p).to_subtype) pick hi F).trans ?_)
  simp only [Fintype.card_pi,Nat.cast_prod,A,Fintype.card_coe]

/-- The first lost representative in each selected successful row has
the uniform product mass conditional on the pattern. Multiplication by
the pattern mass keeps the statement valid at both endpoint rates. -/
theorem first_lost_joint_mass (γ : ℝ) (Y : Finset V)
    (blk : Fin b × Fin N → Finset V) (hsub : ∀ p, blk p ⊆ Y)
    (hd : ∀ p q, p ≠ q → Disjoint (blk p) (blk q)) (hn : ∀ p, (blk p).Nonempty)
    (pat : Fin b × Fin N → Bool) (cap : ℕ)
    (u : ∀ i, ↥(blk (chosenBlocks cap pat i))) :
    (∑ r : ∀ p, ↥(blk p), ∑ S ∈ Y.powerset,
      if flags (fun p => (r p).val) S = pat ∧ (fun i => r (chosenBlocks cap pat i)) = u
      then maskWeightOn Y γ S else 0) / Fintype.card (∀ p, ↥(blk p)) =
        patternWeight γ pat / ∏ i, ((blk (chosenBlocks cap pat i)).card : ℝ) := by
  have hi : Function.Injective (chosenBlocks cap pat) := by
    intro i j he
    by_contra hne
    exact chosenBlocks_distinct_rows cap pat hne (congrArg Prod.fst he)
  have he := selected_joint_law γ Y blk hsub hd hn pat (chosenBlocks cap pat) hi
    (fun t => if t = u then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,← mul_div_assoc] at he
  simpa only [ite_and,mul_one] using he

end
end Paper.MaskAverage
