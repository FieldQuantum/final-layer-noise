import Paper.ProtocolSumPacking
import Paper.EmpiricalWeakCollisionRows

/-!
# SM S9. Exact linear XEB at a fixed fault trajectory and readout mask

The matrix that determines the window proposal comes from the faulted
state. The entries scored against this proposal come from the noiseless
state, with the directional replacement probabilities already averaged.
The factor multiplying the resulting dot product is the full patch size
in Hilbert space. All formulas use finite sums of real numbers.
-/

set_option autoImplicit false
namespace Paper.Empirical.ProtocolSum

open FinalLayer (push)
open Finset Paper.Sampler Paper.ObservableMean
open Paper.Circuit (Site)
open Paper.Empirical.Patch Paper.Empirical.Patch.Split
noncomputable section

section Block

variable {A C : Type} [Fintype A] [Fintype C]

/-- At a fixed retained middle string, the column sums are P(AB), the row
sums are P(BC), and the total is P(B). Skip a zero-mass middle string. -/
theorem cell_guard (m : C → A → ℝ) (hm : ∀ j i, 0 ≤ m j i) (j : C) (i : A) :
    cell m j i = if mass m = 0 then 0 else col m i * row m j / mass m := by
  have hr (c : C) : 0 ≤ row m c := sum_nonneg fun a _ => hm c a
  have ht : 0 ≤ mass m := sum_nonneg fun c _ => hr c
  by_cases h : mass m = 0
  · have hz : row m j = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun c _ => hr c)).mp h j (mem_univ _)
    rw [if_pos h,cell,hz,zero_div,mul_zero]
  · rw [if_neg h,cell,if_pos (ht.lt_of_ne (Ne.symm h)),mul_div_assoc]

/-- One middle string contributes a dot product with a separate ideal
array t. The proposal weights depend on m alone. -/
def mixed (m t : C → A → ℝ) : ℝ :=
  if mass m = 0 then 0 else
    (∑ j, row m j * ∑ i, col m i * t j i) / mass m

theorem mixed_spec (m t : C → A → ℝ) (hm : ∀ j i, 0 ≤ m j i) :
    (∑ j, ∑ i, cell m j i * t j i) = mixed m t := by
  simp_rw [cell_guard m hm]
  by_cases h : mass m = 0
  · simp [mixed,h]
  · simp only [mixed,if_neg h,sum_div,mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring

end Block

variable {X : Type} [DecidableEq X] {T F G : Finset X}

def matrix (u : Bits T → ℝ) (h : F ∪ G = T) (b : Bits (F ∩ G))
    (j : Bits (G \ F)) (i : Bits (F \ G)) :=
  u (layout h (b,j,i))

def blocked (q u : Bits T → ℝ) (h : F ∪ G = T) : ℝ :=
  ∑ b, mixed (matrix q h b) (matrix u h b)

variable [Fintype X] {L : ℕ} {P : (X → Bool) → ℝ}

theorem block_mean (hp : ∀ x, 0 ≤ P x) (u : Bits T → ℝ) (h : F ∪ G = T) :
    mean (fun z => blockLaw P F G (pad T z)) u =
      blocked (marginalDist P T) u h := by
  rw [mean,← Equiv.sum_comp (layout h),Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,block_cell]
  refine sum_congr rfl fun b _ => ?_
  exact mixed_spec (table P h b) (matrix u h b) (fun _ _ => marginalOn_nonneg hp _ _)

/-- The exact output average, including all assignments of the replaced
bits, at a fixed trajectory with Born law P and a fixed replacement mask S.
The score is computed against the noiseless Born law p. -/
def outputSum (p P : (X → Bool) → ℝ) (e₀ e₁ : X → ℝ) (S : Finset X)
    (e : X ↪ Site L) (w : ℕ) :=
  ∑ x, push (proposal P e (univ \ S) w) (fill (fillZero e₀ e₁) S) x *
    ((2 : ℝ)^Fintype.card X * p x - 1)

theorem output_reduced (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (p : (X → Bool) → ℝ) (e₀ e₁ : X → ℝ)
    (he : ∀ i, 0 ≤ e₀ i ∧ 0 ≤ e₁ i ∧ e₀ i + e₁ i ≤ 1)
    (S : Finset X) (e : X ↪ Site L) (w : ℕ) :
    outputSum p P e₀ e₁ S e w =
      2^Fintype.card X * mean (proposal P e (univ \ S) w) (ideal e₀ e₁ p S) - 1 := by
  have hf := fill_stochastic (q := fillZero e₀ e₁) (fun i => (assignment_bounds he i).2) S
  have hq : (∑ x, push (proposal P e (univ \ S) w) (fill (fillZero e₀ e₁) S) x) = 1 := by
    unfold push
    rw [sum_comm]
    simp_rw [← mul_sum,hf.2,mul_one]
    exact proposal_sum hp hs e _ w
  rw [outputSum,← Calibration.exact_average _ _ _ hq,score_reduced]

/-- This includes arbitrary holes in the retained rows, empty row
groups, and all zero-mass middle strings. -/
theorem output_window (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (p : (X → Bool) → ℝ) (e₀ e₁ : X → ℝ)
    (he : ∀ i, 0 ≤ e₀ i ∧ 0 ≤ e₁ i ∧ e₀ i + e₁ i ≤ 1)
    (S : Finset X) (e : X ↪ Site L) (r w : ℕ)
    (hRows : ∀ i ∈ univ \ S, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1) :
    outputSum p P e₀ e₁ S e w =
      2^Fintype.card X * blocked (source P S) (ideal e₀ e₁ p S) (cover e (univ \ S) r w) - 1 := by
  rw [output_reduced hp hs p e₀ e₁ he,funext (proposal_block hp hs e _ r w hRows),source_eq]
  exact congrArg (fun y : ℝ => 2^Fintype.card X * y - 1)
    (block_mean hp (ideal e₀ e₁ p S) (cover e (univ \ S) r w))

/-- When every retained site fits, use just the two reduced arrays.
This also covers a mask with no retained sites. -/
theorem output_full (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (p : (X → Bool) → ℝ) (e₀ e₁ : X → ℝ)
    (he : ∀ i, 0 ≤ e₀ i ∧ 0 ≤ e₁ i ∧ e₀ i + e₁ i ≤ 1)
    (S : Finset X) (e : X ↪ Site L) (w : ℕ)
    (h : ∀ i ∈ univ \ S, ∀ j ∈ univ \ S, (e i).1.val ≤ (e j).1.val+w) :
    outputSum p P e₀ e₁ S e w =
      2^Fintype.card X * (∑ z, source P S z * ideal e₀ e₁ p S z) - 1 := by
  rw [output_reduced hp hs p e₀ e₁ he,no_omission hp hs e _ w h,source_eq]
  rfl

/-- Read a retained entry from the packed array after the descending
coordinate scan. Both input arrays use the same wire order. -/
def compact (S : Finset X) (k : X → Bool → ℝ) (v : ℕ → ℝ) (l : List X)
    (z : Bits (univ \ S)) :=
  scan S k v 0 l (address (l.filter (· ∉ S)) (pad (univ \ S) z))

/-- The arithmetic of marked_score. The blocked branch is needed only
when a retained bit is present at both ends of the row range. -/
def markedScore (v u : ℕ → ℝ) (l : List X) (e₀ e₁ : X → ℝ) (S : Finset X)
    (e : X ↪ Site L) (r w : ℕ) :=
  let T := univ \ S
  let m := compact S (fun _ _ => 1) v l
  let t := compact S (bias e₀ e₁) u l
  2^Fintype.card X * (if (∃ i ∈ T, (e i).1.val = r) ∧ (∃ j ∈ T, (e j).1.val = r+w+1)
    then blocked m t (cover e T r w) else ∑ z, m z * t z) - 1

theorem marked_score (hp : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)
    (p : (X → Bool) → ℝ) (e₀ e₁ : X → ℝ)
    (he : ∀ i, 0 ≤ e₀ i ∧ 0 ≤ e₁ i ∧ e₀ i + e₁ i ≤ 1)
    (S : Finset X) (e : X ↪ Site L) (r w : ℕ)
    (hRows : ∀ i ∈ univ \ S, r ≤ (e i).1.val ∧ (e i).1.val ≤ r+w+1)
    (v u : ℕ → ℝ) (l : List X) (hn : l.Nodup) (hall : ∀ i, i ∈ l)
    (hv : ∀ x, v (address l x) = P x) (hu : ∀ x, u (address l x) = p x) :
    outputSum p P e₀ e₁ S e w = markedScore v u l e₀ e₁ S e r w := by
  have hc : S ⊆ l.toFinset := fun i _ => List.mem_toFinset.mpr (hall i)
  have hm : compact S (fun _ _ => 1) v l = source P S :=
    funext (scan_reduced S _ v P l hn hc hv)
  have ht : compact S (bias e₀ e₁) u l = ideal e₀ e₁ p S :=
    funext (scan_reduced S _ u p l hn hc hu)
  dsimp only [markedScore]
  rw [hm,ht]
  split_ifs with h
  · exact output_window hp hs p e₀ e₁ he S e r w hRows
  · apply output_full hp hs p e₀ e₁ he S e w
    by_contra hf
    exact h ((Calibration.Collision.spans e _ r w hRows).mp hf)

end
end Paper.Empirical.ProtocolSum
