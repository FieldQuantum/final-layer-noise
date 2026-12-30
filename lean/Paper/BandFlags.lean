import BandNoiseAudit
import Paper.MainTheorems

/-!
# Bernoulli flags at distinct representatives

The restriction of the full mask to any injective family of sites has the
same product law. Thus a separately chosen family of representatives is
independent of the complete flag pattern. For a rectangular family we can
also integrate any function of the number of successful rows.
-/

set_option autoImplicit false

namespace Paper.BandFlags

open Finset FinalLayer Paper.MainTheorems Paper.SingleSiteConcrete

variable {ι : Type*} {V : Type} [DecidableEq V]

/-- A flag records whether the mask erases the corresponding representative. -/
def flags (rep : ι → V) (S : Finset V) : ι → Bool :=
  fun i => decide (rep i ∈ S)

variable [Fintype ι] [Fintype V]

/-- The joint flag mass is the Bernoulli product, including at rates zero and one. -/
theorem maskWeight_flags (γ : ℝ) (rep : ι → V) (hinj : Function.Injective rep)
    (pat : ι → Bool) :
    (∑ S : Finset V, if flags rep S = pat then maskWeight γ S else 0) =
      ∏ i, if pat i then γ else 1 - γ := by
  let Y := univ.image rep
  let T := (univ.filter fun i => pat i = true).image rep
  have hT : T ⊆ Y := image_subset_image (filter_subset _ _)
  have hmass : maskWeightOn Y γ T = ∏ i, if pat i then γ else 1 - γ := by
    unfold maskWeightOn
    rw [if_pos hT, Finset.prod_ite (fun _ => γ) (fun _ => 1 - γ), prod_const, prod_const]
    unfold Y T
    rw [card_image_of_injective _ hinj, card_image_of_injective _ hinj]
    have h := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => pat i = true)
    rw [← h, Nat.add_sub_cancel_left]
  let ind (S : Finset V) : ℝ := if flags rep S = pat then 1 else 0
  have hslice (R : Finset V) (hR : R ∈ (univ \ Y).powerset) :
      (∑ U ∈ Y.powerset, maskWeightOn Y γ U * ind (R ∪ U)) = maskWeightOn Y γ T := by
    have hnot (i : ι) : rep i ∉ R := fun hi =>
      (mem_sdiff.mp (mem_powerset.mp hR hi)).2 (mem_image_of_mem rep (mem_univ i))
    rw [sum_eq_single_of_mem T (mem_powerset.mpr hT)]
    · have heq : flags rep (R ∪ T) = pat := by
        funext i
        simp [flags, hnot, T, hinj.mem_finset_image]
      simp [ind, heq]
    · intro U hU hne
      have hdiff : flags rep (R ∪ U) ≠ pat := by
        intro heq
        apply hne
        ext v
        by_cases hv : v ∈ Y
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hv
          simp [T, hinj.mem_finset_image, ← heq, flags, hnot]
        · exact iff_of_false (fun h => hv (mem_powerset.mp hU h)) (fun h => hv (hT h))
      simp [ind, hdiff]
  calc
    _ = ∑ S : Finset V, maskWeight γ S * ind S := by simp [ind, mul_ite]
    _ = _ := by
      rw [maskWeight_split Y γ]
      rw [sum_congr rfl (fun R hR => congrArg (maskWeightOn (univ \ Y) γ R * ·) (hslice R hR)),
        ← sum_mul, maskWeightOn_sum_one, one_mul, hmass]

/-- For a normalized law on representative choices, the joint mass of a
choice and a pattern factors into their marginals under the full mask. -/
theorem maskWeight_flags_independent {A : Type*} [Fintype A]
    (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (γ : ℝ)
    (rep : A → ι → V) (hinj : ∀ a, Function.Injective (rep a)) (a : A) (pat : ι → Bool) :
    (∑ S : Finset V, if flags (rep a) S = pat then μ a * maskWeight γ S else 0) =
      μ a * ∑ j, ∑ S : Finset V, if flags (rep j) S = pat then μ j * maskWeight γ S else 0 :=
  BandAudit.flags_independent μ (maskWeight γ) (fun j => flags (rep j)) hμ
    (fun p => ∏ i, if p i then γ else 1 - γ)
    (fun j => maskWeight_flags γ (rep j) (hinj j)) a pat

/-- Each of the `b` rows succeeds when at least one of its `N` representatives
is erased. The identity holds for arbitrary functions of the success count. -/
theorem maskWeight_succRows_eq_trials {b N : ℕ} (γ : ℝ)
    (rep : Fin b × Fin N → V) (hinj : Function.Injective rep) (g : ℕ → ℝ) :
    (∑ S : Finset V, maskWeight γ S * g (succRows (flags rep S)).card) =
      trials (1 - (1 - γ) ^ N) b g := by
  have h (pat : Fin b × Fin N → Bool) :
      patternWeight γ pat =
        ∑ S : Finset V, if flags rep S = pat then maskWeight γ S else 0 :=
    (maskWeight_flags γ rep hinj pat).symm
  rw [← sum_patternWeight_eq_trials]
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset (Fin b × Fin N → Bool)))]
  simp [ite_mul]

omit [Fintype V] in
/-- Integrate a statistic of the flags inside `Y`, leaving the exterior mask fixed. -/
theorem maskWeightOn_flags {b N : ℕ} (γ : ℝ) (Y : Finset V)
    (rep : Fin b × Fin N → V) (hmem : ∀ i, rep i ∈ Y) (hinj : Function.Injective rep)
    (g : (Fin b × Fin N → Bool) → ℝ) :
    (∑ S ∈ Y.powerset, maskWeightOn Y γ S * g (flags rep S)) =
      ∑ pat, patternWeight γ pat * g pat := by
  have h (pat : Fin b × Fin N → Bool) :
      patternWeight γ pat =
        ∑ S ∈ Y.powerset, if flags rep S = pat then maskWeightOn Y γ S else 0 := by
    rw [← sum_filter]
    simp only [funext_iff, flags]
    exact (maskWeightOn_pushforward_pattern γ rep hmem hinj pat).symm
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm (s := (univ : Finset (Fin b × Fin N → Bool)))]
  simp [ite_mul]

/-- A pointwise comparison may discard losses in `Y` except the flagged
representatives. If the representative average of the comparison at each
fixed exterior mask and pattern is bounded by `x` of the success count, the
original mask average is bounded by the corresponding binomial expectation.
This formulation never divides by the probability of a pattern. -/
theorem maskWeight_le_trials_of_flags {A : Type*} [Fintype A] {b N : ℕ}
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (Y : Finset V)
    (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hn : ∑ a, μ a = 1)
    (rep : A → Fin b × Fin N → V) (hmem : ∀ a i, rep a i ∈ Y)
    (hinj : ∀ a, Function.Injective (rep a)) (err : Finset V → ℝ)
    (bound : Finset V → A → (Fin b × Fin N → Bool) → ℝ) (x : ℕ → ℝ)
    (hpoint : ∀ R ⊆ univ \ Y, ∀ S ⊆ Y, ∀ a,
      err (R ∪ S) ≤ bound R a (flags (rep a) S))
    (havg : ∀ R ⊆ univ \ Y, ∀ pat, (∑ a, μ a * bound R a pat) ≤ x (succRows pat).card) :
    (∑ S : Finset V, maskWeight γ S * err S) ≤ trials (1 - (1 - γ) ^ N) b x := by
  let Rest := univ \ Y
  rw [maskWeight_split Y γ]
  have hslice (R : Finset V) (hR : R ⊆ Rest) :
      (∑ S ∈ Y.powerset, maskWeightOn Y γ S * err (R ∪ S)) ≤
        trials (1 - (1 - γ) ^ N) b x := by
    rw [← sum_patternWeight_eq_trials]
    calc
      _ = ∑ a, μ a * ∑ S ∈ Y.powerset, maskWeightOn Y γ S * err (R ∪ S) := by
        rw [← sum_mul, hn, one_mul]
      _ ≤ ∑ a, μ a * ∑ S ∈ Y.powerset,
          maskWeightOn Y γ S * bound R a (flags (rep a) S) := by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sum_le_sum fun S hS => ?_) (hμ a)
        exact mul_le_mul_of_nonneg_left (hpoint R hR S (mem_powerset.mp hS) a)
          (maskWeightOn_nonneg h0 h1)
      _ = ∑ pat, patternWeight γ pat * ∑ a, μ a * bound R a pat := by
        have heq (a : A) := maskWeightOn_flags γ Y (rep a) (hmem a) (hinj a) (bound R a)
        simp_rw [heq, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ ≤ _ := by
        refine sum_le_sum fun pat _ => mul_le_mul_of_nonneg_left (havg R hR pat) ?_
        exact prod_nonneg fun _ _ => ite_nonneg h0 (sub_nonneg.mpr h1)
  calc
    _ ≤ ∑ R ∈ Rest.powerset, maskWeightOn Rest γ R * trials (1 - (1 - γ) ^ N) b x :=
      sum_le_sum fun R hR => mul_le_mul_of_nonneg_left (hslice R (mem_powerset.mp hR))
        (maskWeightOn_nonneg h0 h1)
    _ = _ := by rw [← sum_mul, maskWeightOn_sum_one, one_mul]

end Paper.BandFlags
