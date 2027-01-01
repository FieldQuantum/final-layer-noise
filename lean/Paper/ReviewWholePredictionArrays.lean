import Paper.EmpiricalPatchKernel

/-!
# S9. The arrays in the last-row prediction shortcut

The full word has type Ω. The maps first and middle read the retained
part of the first and middle blocks. The map last reads the *full* last
block, and keep forgets its erased positions. For example Ω may be a
product of three finite sets, with an arbitrary discard map on each
factor. We do not require a product law or surjectivity.

The arrays v and t are evaluated before discarding any last-block bits.
Summing matching entries only after selecting that block implements the
retained marginal in the matched-mask ratio.
-/

set_option autoImplicit false
namespace Paper.Empirical.Patch.Prediction

open Finset
open scoped Classical
noncomputable section

structure View (Ω A B J C : Type) where
  first : Ω → A
  middle : Ω → B
  last : Ω → J
  keep : J → C

variable {Ω A B J C : Type} (V : View Ω A B J C)

/-- The order of coordinates agrees with `Split.Parts`. -/
def read (x : Ω) : B × C × A := (V.middle x, V.keep (V.last x), V.first x)

/-- Either exterior observation is constant. The test also covers discard
maps into a larger space with only one possible value. -/
def erased : Prop :=
  (∀ x y, V.first x = V.first y) ∨ (∀ j k, V.keep j = V.keep k)

variable [Fintype Ω] (P : Ω → ℝ)

/-- Full last assignment j, retained middle b and retained first a. -/
def v (b : B) (a : A) (j : J) :=
  ∑ x, if V.middle x = b ∧ V.last x = j ∧ V.first x = a then P x else 0

/-- Full last assignment j and retained middle b, with all of the first
block summed out. -/
def t (b : B) (j : J) :=
  ∑ x, if V.middle x = b ∧ V.last x = j then P x else 0

def exact (z : B × C × A) := ∑ x, if read V x = z then P x else 0

private theorem indicator_sum (q : Prop) [Decidable q] (w : Ω → ℝ) :
    (if q then ∑ x, w x else 0) = ∑ x, if q then w x else 0 := by
  by_cases h : q <;> simp [h]

variable [Fintype J]

def pre (b : B) (a : A) := ∑ j, v V P b a j

def mass (b : B) := ∑ j, t V P b j

def joint (b : B) (c : C) (a : A) :=
  ∑ j, if V.keep j = c then v V P b a j else 0

def tail (b : B) (c : C) :=
  ∑ j, if V.keep j = c then t V P b j else 0

theorem pre_eq (b : B) (a : A) :
    pre V P b a = ∑ x, if V.middle x = b ∧ V.first x = a then P x else 0 := by
  unfold pre v
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (V.last x)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem mass_eq (b : B) :
    mass V P b = ∑ x, if V.middle x = b then P x else 0 := by
  unfold mass t
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (V.last x)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem joint_eq (b : B) (c : C) (a : A) :
    joint V P b c a = exact V P (b,c,a) := by
  unfold joint v exact
  simp_rw [indicator_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (V.last x)]
  · simp [read,← ite_and,and_left_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem tail_eq (b : B) (c : C) :
    tail V P b c = ∑ x, if V.middle x = b ∧ V.keep (V.last x) = c then P x else 0 := by
  unfold tail t
  simp_rw [indicator_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (V.last x)]
  · simp [← ite_and,and_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

section Bounds

variable {P} (hp : ∀ x, 0 ≤ P x)
include hp

omit [Fintype J] in
theorem exact_nonneg (z : B × C × A) : 0 ≤ exact V P z := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact hp _
  · exact le_rfl

omit [Fintype J] in
theorem t_nonneg (b : B) (j : J) : 0 ≤ t V P b j := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact hp _
  · exact le_rfl

theorem exact_le_pre (b : B) (c : C) (a : A) :
    exact V P (b,c,a) ≤ pre V P b a := by
  rw [pre_eq,exact]
  refine sum_le_sum fun x _ => ?_
  simp only [read,Prod.mk.injEq]
  split
  · next h => rw [if_pos ⟨h.1,h.2.2⟩]
  · split
    · exact hp _
    · exact le_rfl

theorem exact_le_tail (b : B) (c : C) (a : A) :
    exact V P (b,c,a) ≤ tail V P b c := by
  rw [tail_eq,exact]
  refine sum_le_sum fun x _ => ?_
  simp only [read,Prod.mk.injEq]
  split
  · next h => rw [if_pos ⟨h.1,h.2.1⟩]
  · split
    · exact hp _
    · exact le_rfl

theorem pre_le_mass (b : B) (a : A) : pre V P b a ≤ mass V P b := by
  rw [pre_eq,mass_eq]
  refine sum_le_sum fun x _ => ?_
  split
  · next h => rw [if_pos h.1]
  · split
    · exact hp _
    · exact le_rfl

theorem tail_le_mass (b : B) (c : C) : tail V P b c ≤ mass V P b := by
  rw [tail_eq,mass_eq]
  refine sum_le_sum fun x _ => ?_
  split
  · next h => rw [if_pos h.1]
  · split
    · exact hp _
    · exact le_rfl

theorem input_support (x : Ω) (hx : 0 < P x) :
    0 < pre V P (V.middle x) (V.first x) ∧ 0 < mass V P (V.middle x) := by
  have he : 0 < exact V P (read V x) := by
    apply hx.trans_le
    unfold exact
    have h := single_le_sum (f := fun y => if read V y = read V x then P y else 0)
      (fun y _ => ite_nonneg (hp y) le_rfl) (mem_univ x)
    simpa only [if_true] using h
  have hpre := he.trans_le (exact_le_pre V hp _ _ _)
  exact ⟨hpre,hpre.trans_le (pre_le_mass V hp _ _)⟩

theorem tail_support (b : B) (j : J) (hj : 0 < t V P b j) :
    0 < tail V P b (V.keep j) := by
  apply hj.trans_le
  unfold tail
  have h := single_le_sum (f := fun k => if V.keep k = V.keep j then t V P b k else 0)
    (fun k _ => ite_nonneg (t_nonneg V hp b k) le_rfl) (mem_univ j)
  simpa only [if_true] using h

end Bounds

section Marginals

theorem pre_col [Fintype C] (b : B) (a : A) :
    pre V P b a = Split.col (fun c i => exact V P (b,c,i)) a := by
  unfold Split.col
  simp_rw [← joint_eq,joint]
  rw [sum_comm]
  simp [pre]

theorem tail_row [Fintype A] (b : B) (c : C) :
    tail V P b c = Split.row (fun j a => exact V P (b,j,a)) c := by
  rw [tail_eq,Split.row]
  unfold exact
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (V.first x)]
  · simp [read]
  · intro i _ hi
    simp [read,Ne.symm hi]
  · simp

theorem mass_table [Fintype A] [Fintype C] (b : B) :
    mass V P b = Split.mass (fun c a => exact V P (b,c,a)) := by
  unfold Split.mass
  simp_rw [← tail_row,tail]
  rw [sum_comm]
  simp [mass]

omit [Fintype J] in
theorem exact_sum [Fintype A] [Fintype B] [Fintype C] : ∑ z, exact V P z = ∑ x, P x := by
  unfold exact
  rw [sum_comm]
  simp

end Marginals
end
end Paper.Empirical.Patch.Prediction
