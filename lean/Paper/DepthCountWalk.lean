import Paper.DepthCountKernel
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonbacktracking walks and their signed areas

The newest direction comes first in a path. In the horizontal frame x
is the tangential coordinate and y is the normal coordinate. On rotating
the frame take x to be minus the old y, and y to be the old x. In both
frames the area measured by -∑y Δx agrees with the signed area when
the walk returns to its axis.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk

inductive Dir
  | east | west | north | south
  deriving DecidableEq

open Dir
abbrev Path := List Dir

def opp : Dir → Dir
  | east => west
  | west => east
  | north => south
  | south => north

def x : Path → ℤ
  | [] => 0
  | east :: w => x w + 1
  | west :: w => x w - 1
  | north :: w => x w
  | south :: w => x w

def y : Path → ℤ
  | [] => 0
  | east :: w => y w
  | west :: w => y w
  | north :: w => y w + 1
  | south :: w => y w - 1

def area : Path → ℤ
  | [] => 0
  | east :: w => area w - y w
  | west :: w => area w + y w
  | north :: w => area w
  | south :: w => area w

def h : Path → ℕ
  | [] => 0
  | east :: w => h w + 1
  | west :: w => h w + 1
  | north :: w => h w
  | south :: w => h w

def v : Path → ℕ
  | [] => 0
  | east :: w => v w
  | west :: w => v w
  | north :: w => v w + 1
  | south :: w => v w + 1

/-- Tangential-displacement degree of a walk of length m.
It is the ceiling of (m+x)/2. -/
def index : Path → ℕ
  | [] => 0
  | east :: w => index w + 1
  | west :: w => index w
  | north :: w => index w + ((y w + 1) % 2).toNat
  | south :: w => index w + ((y w - 1) % 2).toNat

def permit (t n : Bool) : Dir → Bool
  | east | west => t
  | north | south => n

def available (P : Mode) (w : Path) : Dir → Bool :=
  permit (P.tangential (y w)) (P.rotated || decide (x w % 2 = P.odd.toNat))

def directions : List Dir := [east, west, north, south]

def choices (P : Mode) (w : Path) : List Dir :=
  directions.filter fun d => available P w d && decide (w.head? ≠ some (opp d))

def extend (P : Mode) (w : Path) : List Path :=
  (choices P w).map (fun d => d :: w)

def paths (P : Mode) : ℕ → List Path
  | 0 => [[]]
  | n+1 => (paths P n).flatMap (extend P)

theorem mem_choices {P : Mode} {w : Path} {d : Dir} :
    d ∈ choices P w ↔ available P w d = true ∧ w.head? ≠ some (opp d) := by
  have hd : d ∈ directions := by cases d <;> simp [directions]
  simp [choices,hd]

theorem mem_paths {P : Mode} {n : ℕ} {w : Path} {d : Dir} :
    d :: w ∈ paths P (n+1) ↔ w ∈ paths P n ∧ available P w d = true ∧
      w.head? ≠ some (opp d) := by
  simp [paths, extend, mem_choices]

theorem nonempty {P : Mode} {n : ℕ} : [] ∉ paths P (n+1) := by
  simp [paths,extend]

theorem length_path {P : Mode} {n : ℕ} {w : Path} (hw : w ∈ paths P n) :
    w.length = n := by
  induction n generalizing w with
  | zero => simp [paths] at hw; simp [hw]
  | succ n ih =>
    cases w with
    | nil => exact (nonempty hw).elim
    | cons d w => simp [ih (mem_paths.mp hw).1]

theorem choices_le (P : Mode) (w : Path) (hw : w ≠ []) : (choices P w).length ≤ 3 := by
  cases w with
  | nil => contradiction
  | cons d w =>
    have hs (u : Dir) (a b : Bool) :
        (directions.filter fun e => permit a b e && decide (some u ≠ some (opp e))).length ≤ 3 := by
      cases u <;> cases a <;> cases b <;> decide
    exact hs d (P.tangential (y (d :: w)))
      (P.rotated || decide (x (d :: w) % 2 = P.odd.toNat))

theorem size_le (P : Mode) (n : ℕ) : (paths P n).length ≤ 4 * 3^n := by
  induction n with
  | zero => simp [paths]
  | succ n ih =>
    cases n with
    | zero =>
      simp only [paths, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        extend, List.length_map]
      exact (List.length_filter_le _ directions).trans (by decide)
    | succ n =>
      rw [paths, List.length_flatMap]
      apply le_trans (List.sum_le_card_nsmul _ 3 ?_)
      · rw [List.length_map, nsmul_eq_mul, pow_succ _ (n+1), ← mul_assoc]
        exact Nat.mul_le_mul_right _ ih
      · intro k hk
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
        rw [extend, List.length_map]
        exact choices_le P w fun e => nonempty (e ▸ hw)

theorem hv (w : Path) : h w + v w = w.length := by
  induction w with
  | nil => rfl
  | cons d w ih => cases d <;> simp only [h,v,List.length_cons] <;> omega

theorem y_le (w : Path) : (y w).natAbs ≤ v w := by
  induction w with
  | nil => decide
  | cons d w ih => cases d <;> simp only [y,v] <;> omega

theorem area_bound (w : Path) : (area w).natAbs ≤ h w * v w := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have hy := y_le w
    cases d <;> simp only [area,h,v, Nat.add_mul,Nat.mul_add,one_mul,mul_one] <;> omega

theorem area_offset {P : Mode} {n : ℕ} {w : Path} (hw : w ∈ paths P n) :
    (area w).natAbs ≤ Kernel.offset n := by
  apply (area_bound w).trans
  have he := (hv w).trans (length_path hw)
  unfold Kernel.offset
  rw [← he]
  have h₀ : 4 * (h w * v w) ≤ (h w + v w) * (h w + v w) := by
    nlinarith [sq_nonneg ((h w : ℤ) - v w)]
  omega

theorem row_bound {P : Mode} {n : ℕ} {w : Path} (hw : w ∈ paths P n) :
    (y w).natAbs ≤ n := by
  have he := (hv w).trans (length_path hw)
  exact (y_le w).trans (by omega)

theorem index_le (w : Path) : index w ≤ w.length := by
  induction w with
  | nil => decide
  | cons d w ih => cases d <;> simp only [index,List.length_cons] <;> omega

theorem index_eq (w : Path) : 2 * (index w : ℤ) = w.length + x w + y w % 2 := by
  induction w with
  | nil => decide
  | cons d w ih => cases d <;> simp only [index,x,y,List.length_cons] <;> omega

theorem x_parity {P : Mode} {n : ℕ} {w : Path} (hw : w ∈ paths P n) :
    x w % 2 = ((n : ℤ) + y w) % 2 := by
  have he := index_eq w
  rw [length_path hw] at he
  omega

/-- The parity saved by alignment of the matching lets the integer
implementation store only every other area coefficient. -/
theorem area_parity {P : Mode} {n : ℕ} {w : Path} (hw : w ∈ paths P n) :
    if P.rotated then (area w + (P.odd.toNat : ℤ) * x w) % 2 = 0
    else (area w + (x w - P.odd.toNat) * y w) % 2 = 0 := by
  induction n generalizing w with
  | zero => simp [paths] at hw; simp [hw,area,x,y]
  | succ n ih =>
    cases w with
    | nil => exact (nonempty hw).elim
    | cons d w =>
      obtain ⟨hw,hd,_⟩ := mem_paths.mp hw
      have hi := ih hw
      cases hr : P.rotated
      · simp only [hr, Bool.false_eq_true, if_false] at hi ⊢
        cases d <;> simp only [area,x,y] <;>
          simp only [available,permit,hr,Bool.false_or,decide_eq_true_eq] at hd
        · convert hi using 2; ring
        · convert hi using 2; ring
        · rw [show area w + (x w - (P.odd.toNat : ℤ)) * (y w + 1) =
            (area w + (x w - P.odd.toNat) * y w) + x w - P.odd.toNat by ring]
          omega
        · rw [show area w + (x w - (P.odd.toNat : ℤ)) * (y w - 1) =
            (area w + (x w - P.odd.toNat) * y w) - x w + P.odd.toNat by ring]
          omega
      · simp only [hr,if_true] at hi ⊢
        cases d <;> simp only [area,x,y]
        · simp only [available,permit,Mode.tangential,hr,Bool.not_true,Bool.false_or,
            decide_eq_true_eq] at hd
          rw [mul_add,mul_one]
          omega
        · simp only [available,permit,Mode.tangential,hr,Bool.not_true,Bool.false_or,
            decide_eq_true_eq] at hd
          rw [mul_sub,mul_one]
          omega
        · exact hi
        · exact hi

end Paper.DepthCount.Walk
