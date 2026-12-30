import Paper.Sampler
import FinalLayer.Walsh

/-!
# The four unnormalized probabilities for one reveal in S3

Every table below is computed by summing the actual mass function over
the prescribed bit records. The determinant uses bit order false, true,
equivalently spin order +1, -1. The formulas remain valid at null records.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit.Reveal
open Finset FinalLayer Paper.Sampler
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {p : (V → Bool) → ℝ} {F : Finset V} {i j : V} {x : V → Bool}

abbrev Table := Bool → Bool → ℝ

def joint (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool) : Table :=
  fun a b => ∑ y ∈ univ.filter (fun y => agreeOn F x y ∧ y i = a ∧ y j = b), p y

def total (J : Table) := mass (J false false) (J false true) (J true false) (J true true)

def determinant (J : Table) := det4 (J false false) (J false true) (J true false) (J true true)

theorem joint_nonneg (hp : ∀ y, 0 ≤ p y) (F : Finset V) (i j : V) (x : V → Bool)
    (a b : Bool) : 0 ≤ joint p F i j x a b :=
  sum_nonneg fun y _ => hp y

theorem sum_joint (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool)
    (f : Table) :
    let J := joint p F i j x
    (∑ y ∈ univ.filter (agreeOn F x), p y * f (y i) (y j)) =
      J false false * f false false + J false true * f false true +
      J true false * f true false + J true true * f true true := by
  intro J
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := (univ : Finset (Bool × Bool))) (g := fun y : V → Bool => (y i, y j))
    (fun _ _ => mem_univ _), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hf (a b : Bool) :
      (∑ y ∈ (univ.filter (agreeOn F x)).filter (fun y => (y i, y j) = (a,b)),
        p y * f (y i) (y j)) = J a b * f a b := by
    have he : (univ.filter (agreeOn F x)).filter (fun y => (y i, y j) = (a,b)) =
        univ.filter (fun y => agreeOn F x y ∧ y i = a ∧ y j = b) := by
      ext y
      simp [and_assoc]
    unfold J joint
    rw [he, sum_mul]
    exact sum_congr rfl fun y hy => by
      have h := (mem_filter.mp hy).2
      rw [h.2.1, h.2.2]
  rw [hf, hf, hf, hf]
  ring

theorem total_joint (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool) :
    total (joint p F i j x) = marginalOn p F x := by
  simpa only [mul_one] using (sum_joint p F i j x (fun _ _ => 1)).symm

theorem joint_row (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool)
    (a : Bool) :
    (∑ y ∈ univ.filter (fun y => agreeOn F x y ∧ y i = a), p y) =
      joint p F i j x a false + joint p F i j x a true := by
  have h := sum_joint p F i j x (fun r _ => if r = a then 1 else 0)
  have he : (univ.filter (agreeOn F x)).filter (fun y => y i = a) =
      univ.filter (fun y => agreeOn F x y ∧ y i = a) := by ext y; simp
  rw [← he, sum_filter]
  cases a <;> simpa only [mul_ite, mul_one, mul_zero, ↓reduceIte, Bool.false_eq_true,
    Bool.true_eq_false, zero_add, add_zero] using h

theorem joint_swap (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool)
    (a b : Bool) : joint p F i j x a b = joint p F j i x b a := by
  unfold joint
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  simp [and_comm]

theorem joint_column (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool)
    (b : Bool) :
    (∑ y ∈ univ.filter (fun y => agreeOn F x y ∧ y j = b), p y) =
      joint p F i j x false b + joint p F i j x true b := by
  rw [joint_row p F j i x, joint_swap p F j i x b false, joint_swap p F j i x b true]

theorem inserted_mass (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool) :
    marginalOn p (insert j F) x =
      joint p F i j x false (x j) + joint p F i j x true (x j) := by
  rw [← joint_column]
  unfold marginalOn
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  simp [agreeOn, and_comm]

theorem inserted_entry (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool)
    (a : Bool) :
    (∑ y ∈ univ.filter (fun y => agreeOn (insert j F) x y ∧ y i = a), p y) =
      joint p F i j x a (x j) := by
  unfold joint
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  simp [agreeOn, and_assoc, and_comm, and_left_comm]

theorem spin_row (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool) :
    let J := joint p F i j x
    condSpinOn p F i x = (J false false + J false true - J true false - J true true) /
      total J := by
  intro J
  unfold condSpinOn condFalseOn
  dsimp only
  rw [← total_joint p F i j x, joint_row p F i j x]
  by_cases hm : total J = 0
  · rw [if_pos hm, hm, div_zero]
    norm_num
  · rw [if_neg hm]
    unfold J total mass at hm ⊢
    field_simp [hm]
    ring

theorem spin_column (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool) :
    let J := joint p F i j x
    condSpinOn p F j x = (J false false - J false true + J true false - J true true) /
      total J := by
  intro J
  unfold condSpinOn condFalseOn
  dsimp only
  rw [← total_joint p F i j x, joint_column p F i j x]
  by_cases hm : total J = 0
  · rw [if_pos hm, hm, div_zero]
    norm_num
  · rw [if_neg hm]
    unfold J total mass at hm ⊢
    field_simp [hm]
    ring

theorem spin_insert (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool) :
    let J := joint p F i j x
    condSpinOn p (insert j F) i x =
      (J false (x j) - J true (x j)) / (J false (x j) + J true (x j)) := by
  intro J
  unfold condSpinOn condFalseOn
  dsimp only
  rw [inserted_mass p F i j x, inserted_entry p F i j x]
  split_ifs with hm
  · rw [hm, div_zero]
    norm_num
  · unfold J
    field_simp [hm]
    ring

theorem covariance (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool) :
    let J := joint p F i j x
    condCovOn p F i j x = 4 * determinant J / (total J)^2 := by
  intro J
  unfold condCovOn
  dsimp only
  rw [← total_joint p F i j x]
  split_ifs with hm
  · rw [hm]
    norm_num
  · rw [sum_joint p F i j x (fun a b => (signBit a - condSpinOn p F i x) * signBit b),
      spin_row p F i j x]
    simp only [signBit]
    unfold J determinant det4
    unfold total mass at hm ⊢
    field_simp [hm]
    ring

/-- Covariance of the two indicators of outcome one, in the bit convention. -/
def bitCovariance (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool) :=
  if marginalOn p F x = 0 then 0 else
    joint p F i j x true true / marginalOn p F x -
      condBitOn p F i x true * condBitOn p F j x true

theorem covariance_bit (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool) :
    condCovOn p F i j x = 4 * bitCovariance p F i j x := by
  rw [covariance]
  unfold bitCovariance condBitOn bit condFalseOn
  simp only [ite_true]
  rw [← total_joint p F i j x, joint_row p F i j x, joint_column p F i j x]
  split_ifs with hm
  · rw [hm]
    norm_num
  · unfold determinant det4
    unfold total mass at hm ⊢
    field_simp [hm]
    ring

/-- The signed bit numerator in the proof outline, including the zero-mass case. -/
theorem numerator (p : (V → Bool) → ℝ) (F : Finset V) (i j : V) (x : V → Bool)
    (b : Bool) :
    joint p F i j x true b * marginalOn p F x -
      (∑ y ∈ univ.filter (fun y => agreeOn F x y ∧ y i = true), p y) *
      (∑ y ∈ univ.filter (fun y => agreeOn F x y ∧ y j = b), p y) =
        (if b then 1 else -1) * determinant (joint p F i j x) := by
  rw [← total_joint p F i j x, joint_row p F i j x, joint_column p F i j x]
  cases b <;> simp only [determinant, det4, total, mass, Bool.false_eq_true,
    ite_false, ite_true] <;> ring

end
end Paper.CycleCircuit.Reveal
