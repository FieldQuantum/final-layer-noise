import Paper.EmpiricalCalibration

/-!
# SM S9. Eliminating discarded coordinates in the exact XEB sum

For one fixed mask, sum the faulted distribution along each discarded
axis. On the ideal score array, use the two probabilities of the reported
bit instead. Both passes can use any order of the discarded axes.
-/

set_option autoImplicit false
namespace Paper.Empirical.ProtocolSum

open FinalLayer (bit push)
open Finset Paper.Sampler Paper.ObservableMean
open Paper.Empirical.Patch Paper.Empirical.Calibration
noncomputable section

variable {X : Type} [DecidableEq X]

/-- The head coordinate is eliminated after the coordinates in the tail. -/
def sweep (k : X → Bool → ℝ) (P : (X → Bool) → ℝ) :
    List X → (X → Bool) → ℝ
  | [] => P
  | i :: l => fun x =>
    k i false * sweep k P l (Function.update x i false) +
    k i true * sweep k P l (Function.update x i true)

def weighted (k : X → Bool → ℝ) (P : (X → Bool) → ℝ) (S : Finset X) (x : X → Bool) :=
  P x * ∏ i ∈ S, k i (x i)

variable [Fintype X]

private theorem agree_update {S : Finset X} {i : X} (hi : i ∉ S) (x y : X → Bool)
    (b : Bool) :
    agreeOn (univ \ S) (Function.update x i b) y ↔
      agreeOn (univ \ insert i S) x y ∧ y i = b := by
  constructor
  · intro h
    refine ⟨?_,by simpa using h i (by simp [hi])⟩
    intro j hj
    simp only [mem_sdiff,mem_univ,true_and,mem_insert,not_or] at hj
    simpa [Function.update_of_ne hj.1] using h j (by simp [hj.2])
  · rintro ⟨h,hb⟩ j hj
    by_cases he : j = i
    · subst j
      simpa using hb
    · rw [Function.update_of_ne he]
      exact h j (by simp [he,(mem_sdiff.mp hj).2])

theorem collapse_insert (k : X → Bool → ℝ) (P : (X → Bool) → ℝ)
    {S : Finset X} {i : X} (hi : i ∉ S) (x : X → Bool) :
    marginalOn (weighted k P (insert i S)) (univ \ insert i S) x =
      k i false * marginalOn (weighted k P S) (univ \ S) (Function.update x i false) +
      k i true * marginalOn (weighted k P S) (univ \ S) (Function.update x i true) := by
  simp only [marginalOn,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases ha : agreeOn (univ \ insert i S) x y <;> cases hy : y i <;>
    simp [agree_update hi,ha,hy,weighted,prod_insert hi] <;> ring

theorem sweep_spec (k : X → Bool → ℝ) (P : (X → Bool) → ℝ) {l : List X}
    (hl : l.Nodup) (x : X → Bool) :
    sweep k P l x = marginalOn (weighted k P l.toFinset) (univ \ l.toFinset) x := by
  induction l generalizing x with
  | nil =>
    have h : univ.filter (agreeOn (univ : Finset X) x) = {x} := by
      ext y
      simp [agreeOn,funext_iff]
    simp [sweep,marginalOn,h,weighted]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have hi' : i ∉ l.toFinset := by simpa using hi
    simp only [sweep,List.toFinset_cons,collapse_insert k P hi',ih hn]

/-- Keep one entry per retained assignment. The padding is ignored
after the indicated coordinates have been eliminated. -/
def reduced (k : X → Bool → ℝ) (P : (X → Bool) → ℝ) (S : Finset X)
    (z : ↥(univ \ S) → Bool) :=
  sweep k P S.toList (pad (univ \ S) z)

theorem reduced_eq (k : X → Bool → ℝ) (P : (X → Bool) → ℝ) (S : Finset X) :
    reduced k P S = marginalDist (weighted k P S) (univ \ S) := by
  funext z
  rw [reduced,sweep_spec k P S.nodup_toList,Finset.toList_toFinset]
  rfl

theorem reduced_order (k : X → Bool → ℝ) (P : (X → Bool) → ℝ) (S : Finset X)
    {l : List X} (hl : l.Nodup) (he : l.toFinset = S) (z : ↥(univ \ S) → Bool) :
    sweep k P l (pad (univ \ S) z) = reduced k P S z := by
  rw [sweep_spec k P hl,he,reduced_eq]
  rfl

def source (P : (X → Bool) → ℝ) := reduced (fun _ _ => 1) P

theorem source_eq (P : (X → Bool) → ℝ) (S : Finset X) :
    source P S = marginalDist P (univ \ S) := by
  have h : weighted (fun _ _ => 1) P S = P := by
    funext y
    simp [weighted]
  rw [source,reduced_eq,h]

/-- A reported one on a replacement has probability e₀/(e₀+e₁). -/
def bias (e₀ e₁ : X → ℝ) (i : X) (b : Bool) : ℝ :=
  let t := e₀ i / (e₀ i + e₁ i)
  if b then t else 1-t

omit [DecidableEq X] [Fintype X] in
theorem bias_eq (e₀ e₁ : X → ℝ) (i : X) (b : Bool) :
    bias e₀ e₁ i b = bit (fillZero e₀ e₁ i) b := by
  cases b <;> simp [bias,bit,fillZero]

theorem impossible_mask (e₀ e₁ : X → ℝ) {S : Finset X} {i : X} (hi : i ∈ S)
    (h : e₀ i + e₁ i = 0) : weight (discard e₀ e₁) S = 0 := by
  rw [weight,prod_eq_zero hi (show discard e₀ e₁ i = 0 from h),zero_mul]

def ideal (e₀ e₁ : X → ℝ) (p : (X → Bool) → ℝ) := reduced (bias e₀ e₁) p

theorem ideal_completions (e₀ e₁ : X → ℝ) (p : (X → Bool) → ℝ) (S : Finset X)
    (z : ↥(univ \ S) → Bool) :
    ideal e₀ e₁ p S z =
      ∑ u, p (join (univ \ S) z u) *
        ∏ i ∈ S, bias e₀ e₁ i (join (univ \ S) z u i) := by
  rw [ideal,reduced_eq,marginal_completions]
  rfl

/-- This score uses the original patch dimension for every mask,
including the mask that discards every site. -/
theorem score_reduced (p : (X → Bool) → ℝ) (e₀ e₁ : X → ℝ) (S : Finset X)
    (q : (↥(univ \ S) → Bool) → ℝ) :
    score (Fintype.card X) p (push q (fill (fillZero e₀ e₁) S)) =
      2^Fintype.card X * mean q (ideal e₀ e₁ p S) - 1 := by
  have h : mean q (ideal e₀ e₁ p S) =
      mean (marginalDist (weighted (bias e₀ e₁) p S) (univ \ S)) q := by
    rw [ideal,reduced_eq]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [score,h,marginal_mean]
  refine congrArg (fun y : ℝ => 2^Fintype.card X * y - 1) (sum_congr rfl fun x _ => ?_)
  rw [push,sum_eq_single (Sampler.restrict (univ \ S) x)]
  · rw [fill_value,if_pos rfl]
    simp only [weighted,bias_eq]
    ring
  · exact fun z _ hz => mul_eq_zero_of_right _ ((fill_value _ _ _ _).trans (if_neg hz))
  · exact fun hz => (hz (mem_univ _)).elim

end
end Paper.Empirical.ProtocolSum
