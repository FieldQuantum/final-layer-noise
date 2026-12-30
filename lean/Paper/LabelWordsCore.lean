import Paper.ReadoutSeeds

/-!
# Integer simulation of the five S7 labels

The first word at each site selects a label. Only common replacements remove
a site from the retained sweep. An extra replacement overwrites a bit after
that bit has been used in retained histories. All retained words come from a
second independent array, including at the endpoints of the common rate.
-/

set_option autoImplicit false

namespace Paper.LabelWords
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.IntegerQuery Paper.ReadoutSeeds

abbrev Label := Option (Bool × Bool)
abbrev Run (L b : ℕ) :=
  ∀ T : Finset (Site L), (↥T → Fin (2^b)) → ↥T → Bool

variable {L b : ℕ}

/-- Four cumulative integer thresholds in the order keep, common zero,
common one, extra zero. The remaining words encode extra one. -/
def choose (c : Label → ℕ) (a : ℕ) : Label :=
  let t₀ := c none
  let t₁ := t₀ + c (some (true, false))
  let t₂ := t₁ + c (some (true, true))
  let t₃ := t₂ + c (some (false, false))
  if a < t₀ then none else
  if a < t₁ then some (true, false) else
  if a < t₂ then some (true, true) else
  if a < t₃ then some (false, false) else some (false, true)

def decode (counts : Site L → Label → ℕ) (r : Words L b) : Site L → Label :=
  fun i => choose (counts i) (r i).val

def common : Label → Bool
  | none => false
  | some (c, _) => c

def writeBit : Label → Bool → Bool
  | none, x => x
  | some (_, y), _ => y

variable {V : Type} [Fintype V] [DecidableEq V]

def commonSet (labels : V → Label) : Finset V :=
  univ.filter fun i => common (labels i)

def overwrite (labels : V → Label) (x : V → Bool) : V → Bool :=
  fun i => writeBit (labels i) (x i)

def runLabels (run : Run L b) (labels : Site L → Label) (r : Words L b) : Site L → Bool :=
  let T := univ \ commonSet labels
  let z := run T (fun j => r j.val)
  overwrite labels (pad T z)

/-- Integer word algorithm parameterized by a retained sampler. -/
def sample (counts : Site L → Label → ℕ) (run : Run L b)
    (r : Seed L b) : Site L → Bool :=
  runLabels run (decode counts r.1) r.2

private theorem interval_count {n a k : ℕ} (h : a+k ≤ n) :
    (univ.filter fun r : Fin n => a ≤ r.val ∧ r.val < a+k).card = k := by
  have he : (univ.filter fun r : Fin n => a ≤ r.val ∧ r.val < a+k) =
      (univ.filter fun r : Fin n => r.val < a+k) \ (univ.filter fun r : Fin n => r.val < a) := by
    ext r
    simp [and_comm]
  have hs : (univ.filter fun r : Fin n => r.val < a) ⊆
      (univ.filter fun r : Fin n => r.val < a+k) :=
    fun _ hr => mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hr).2 (Nat.le_add_right _ _)⟩
  rw [he, card_sdiff hs, word_count h, word_count ((Nat.le_add_right a k).trans h),
    Nat.add_sub_cancel_left]

/-- Exact individual counts. Zero-length intervals are allowed. -/
theorem choose_count {n : ℕ} (c : Label → ℕ) (htot : ∑ t, c t = n) (t : Label) :
    (univ.filter fun r : Fin n => choose c r.val = t).card = c t := by
  simp only [Label, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool] at htot
  let lo : Label → ℕ
    | none => 0
    | some (true, false) => c none
    | some (true, true) => c none + c (some (true, false))
    | some (false, false) => c none + c (some (true, false)) + c (some (true, true))
    | some (false, true) => c none + c (some (true, false)) + c (some (true, true)) +
        c (some (false, false))
  have hle : lo t + c t ≤ n := by
    rcases t with _ | ⟨x,y⟩
    · simp only [lo]; omega
    cases x <;> cases y <;> simp only [lo] <;> omega
  rw [← interval_count hle]
  congr 1
  ext r
  simp only [mem_filter, mem_univ, true_and, choose]
  have h := r.isLt
  rcases t with _ | ⟨x,y⟩
  · simp only [lo]; split_ifs <;> simp <;> omega
  cases x <;> cases y <;> simp only [lo] <;> split_ifs <;> simp <;> omega

noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- Distribution of a deterministic function of a uniformly random finite input. -/
def empirical (f : X → Y) [DecidableEq Y] (y : Y) : ℝ :=
  ((univ.filter fun x => f x = y).card : ℝ) / Fintype.card X

omit [Fintype Y] in
theorem empirical_nonneg [DecidableEq Y] (f : X → Y) (y : Y) :
    0 ≤ empirical f y := by
  unfold empirical
  positivity

theorem empirical_sum [Nonempty X] [DecidableEq Y] (f : X → Y) :
    ∑ y, empirical f y = 1 := by
  unfold empirical
  simp_rw [← sum_boole, ← Finset.sum_div]
  rw [sum_comm]
  simp [Fintype.card_ne_zero]

omit [Fintype Y] in
theorem empirical_equiv [DecidableEq Y] (f : X → Y) (e : Z ≃ X) :
    empirical (fun z => f (e z)) = empirical f := by
  funext y
  unfold empirical
  rw [Fintype.card_congr e, ← sum_boole, ← sum_boole]
  exact congrArg (fun x : ℝ => x / Fintype.card X)
    (e.sum_comp (fun x => if f x = y then (1:ℝ) else 0))

omit [Fintype Z] in
theorem empirical_fst [Nonempty Y] [DecidableEq Z] (f : X → Z) :
    empirical (fun r : X × Y => f r.1) = empirical f := by
  funext z
  unfold empirical
  rw [← sum_boole, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  dsimp only
  simp_rw [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum, sum_boole]
  rw [mul_comm (Fintype.card Y : ℝ), mul_div_mul_right _ _
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

omit [Fintype Z] in
theorem empirical_restrict (T : Finset (Site L)) [DecidableEq Z]
    (f : (↥T → Fin (2^b)) → Z) :
    empirical (fun r : Words L b => f (fun i => r i.val)) = empirical f := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ T) (fun _ => Fin (2^b))
  have he := empirical_equiv (fun r => f r.1) e
  exact he.trans (empirical_fst f)

omit [Fintype Z] in
theorem empirical_comp [DecidableEq Y] [DecidableEq Z] (f : X → Y) (g : Y → Z) :
    empirical (fun x => g (f x)) = push (empirical f)
      (fun y z => if g y = z then 1 else 0) := by
  funext z
  unfold empirical push
  rw [← sum_boole, ← sum_fiberwise univ f, Finset.sum_div]
  apply sum_congr rfl
  intro y _
  rw [div_mul_eq_mul_div, ← nsmul_eq_mul, ← sum_const]
  refine congrArg (fun u : ℝ => u / Fintype.card X) (sum_congr rfl fun x hx => ?_)
  dsimp only
  rw [(mem_filter.mp hx).2]

omit [Fintype Z] in
/-- Two independent inputs. The first specifies the map applied to the second. -/
theorem empirical_pair [DecidableEq Y] [DecidableEq Z] {A : Type} [Fintype A]
    (f : X → Y) (g : Y → A → Z) :
    empirical (fun r : X × A => g (f r.1) r.2) =
      push (empirical f) (fun y => empirical (g y)) := by
  funext z
  unfold empirical push
  rw [← sum_boole, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← sum_fiberwise univ f, Finset.sum_div]
  apply sum_congr rfl
  intro y _
  rw [div_mul_div_comm]
  refine congrArg (fun u : ℝ => u / (Fintype.card X * Fintype.card A)) ?_
  rw [← nsmul_eq_mul, ← sum_const, ← sum_boole]
  refine sum_congr rfl fun x hx => ?_
  dsimp only
  rw [(mem_filter.mp hx).2]

def retainedLaw (run : Run L b) (T : Finset (Site L)) :
    (↥T → Bool) → ℝ := empirical (run T)

def law (counts : Site L → Label → ℕ) (run : Run L b) :
    (Site L → Bool) → ℝ := empirical (sample counts run)

def joint (p : V → Label → ℝ) (labels : V → Label) : ℝ :=
  ∏ i, p i (labels i)

def weight (b : ℕ) (counts : V → Label → ℕ) (i : V) (t : Label) : ℝ :=
  (counts i t : ℝ) / 2^b

/-- Given the entire label vector, run the sampler on its surviving set,
then apply both kinds of replacement to the padded sample. -/
def kernel (a : ∀ T : Finset V, (↥T → Bool) → ℝ) (labels : V → Label) :
    (V → Bool) → ℝ :=
  let T := univ \ commonSet labels
  push (a T) (fun z y => if overwrite labels (pad T z) = y then 1 else 0)

omit [DecidableEq V] [Fintype V] in
theorem weight_nonneg (b : ℕ) (counts : V → Label → ℕ) (i : V) (t : Label) :
    0 ≤ weight b counts i t := by
  unfold weight
  positivity

omit [DecidableEq V] [Fintype V] in
theorem weight_sum (counts : V → Label → ℕ) (htot : ∀ i, ∑ t, counts i t = 2^b) (i : V) :
    ∑ t, weight b counts i t = 1 := by
  unfold weight
  rw [← Finset.sum_div, ← Nat.cast_sum, htot, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity)]

theorem retainedLaw_nonneg (run : Run L b) (T : Finset (Site L)) (z : ↥T → Bool) :
    0 ≤ retainedLaw run T z := empirical_nonneg _ _

theorem retainedLaw_sum (run : Run L b) (T : Finset (Site L)) :
    ∑ z, retainedLaw run T z = 1 := empirical_sum (run T)

theorem law_nonneg (counts : Site L → Label → ℕ) (run : Run L b) (y : Site L → Bool) :
    0 ≤ law counts run y := empirical_nonneg _ _

theorem law_sum (counts : Site L → Label → ℕ) (run : Run L b) :
    ∑ y, law counts run y = 1 := empirical_sum (sample counts run)

/-- Every word array giving a specified label vector is counted exactly once. -/
theorem decode_count (counts : Site L → Label → ℕ)
    (htot : ∀ i, ∑ t, counts i t = 2^b) (labels : Site L → Label) :
    (univ.filter fun r : Words L b => decode counts r = labels).card =
      ∏ i, counts i (labels i) := by
  let P := fun i (a : Fin (2^b)) => choose (counts i) a.val = labels i
  have he : (univ.filter fun r : Words L b => decode counts r = labels) =
      univ.filter fun r => ∀ i, P i (r i) := by
    ext r
    simp only [mem_filter, funext_iff, decode, P]
  rw [he, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypePiEquivPi (p := P)),
    Fintype.card_pi]
  exact prod_congr rfl fun i _ =>
    (Fintype.card_subtype (P i)).trans (choose_count (counts i) (htot i) (labels i))

theorem decode_law (counts : Site L → Label → ℕ)
    (htot : ∀ i, ∑ t, counts i t = 2^b) :
    empirical (decode (b := b) counts) = joint (weight b counts) := by
  funext labels
  unfold empirical
  rw [decode_count counts htot]
  simp only [Words, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, Nat.cast_pow,
    Nat.cast_ofNat, ← prod_div_distrib, joint, weight]

theorem runLabels_law (run : Run L b) (labels : Site L → Label) :
    empirical (runLabels run labels) = kernel (retainedLaw run) labels := by
  let T := univ \ commonSet labels
  let post := fun z => overwrite labels (pad T z)
  exact (empirical_restrict (b := b) T (fun r => post (run T r))).trans
    (empirical_comp (run T) post)

theorem kernel_stochastic (run : Run L b) : Stochastic (kernel (retainedLaw run)) := by
  constructor
  · intro labels y
    rw [← runLabels_law]
    exact empirical_nonneg _ _
  · intro labels
    rw [← runLabels_law]
    exact empirical_sum _

/-- Exact full-string law, including the case of an empty surviving set. -/
theorem law_eq (counts : Site L → Label → ℕ)
    (htot : ∀ i, ∑ t, counts i t = 2^b) (run : Run L b) :
    law counts run = push (joint (weight b counts)) (kernel (retainedLaw run)) := by
  have h := empirical_pair (decode (b := b) counts) (runLabels run)
  simp only [decode_law counts htot, runLabels_law] at h
  exact h

end
end Paper.LabelWords
