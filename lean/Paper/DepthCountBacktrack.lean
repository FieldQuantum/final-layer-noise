import Paper.DepthCountWalk
import Mathlib.Algebra.Order.Field.Rat

/-!
# Removing immediate reversals

Extending a nonempty valid walk by unrestricted steps adds exactly one
forbidden extension. After that reversal the signed area is unchanged.
The number of choices for the outgoing bond of a two-step reversal is
the degree of the base vertex, less one for a nonempty prefix.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk

open Dir

variable {R : Type*} [AddCommMonoid R]

def mass (P : Mode) (n : ℕ) (f : Path → R) : R := ((paths P n).map f).sum

def branch (P : Mode) (w : Path) (f : Path → R) : R := ((extend P w).map f).sum

def full (P : Mode) (w : Path) (f : Path → R) : R :=
  (if P.tangential (y w) then f (east :: w) + f (west :: w) else 0) +
  (if P.rotated || decide (x w % 2 = P.odd.toNat) then
     f (north :: w) + f (south :: w) else 0)

theorem mass_zero (P : Mode) (f : Path → R) : mass P 0 f = f [] := by
  simp [mass,paths]

theorem mass_congr {P : Mode} {n : ℕ} {f g : Path → R}
    (h : ∀ w ∈ paths P n, f w = g w) : mass P n f = mass P n g :=
  congrArg List.sum (List.map_congr_left h)

theorem mass_eq_zero {P : Mode} {n : ℕ} {f : Path → R}
    (h : ∀ w ∈ paths P n, f w = 0) : mass P n f = 0 := by
  rw [mass_congr (g := fun _ => 0) h]
  simp [mass]
  induction (paths P n).length with
  | zero => exact zero_nsmul _
  | succ i ih => rw [succ_nsmul,ih,add_zero]

theorem mass_add (P : Mode) (n : ℕ) (f g : Path → R) :
    mass P n (fun w => f w + g w) = mass P n f + mass P n g :=
  List.sum_map_add

theorem mass_mul {K : Type*} [Semiring K] (P : Mode) (n : ℕ) (c : K) (f : Path → K) :
    mass P n (fun w => c * f w) = c * mass P n f :=
  List.sum_map_mul_left _ _ _

theorem mass_succ (P : Mode) (n : ℕ) (f : Path → R) :
    mass P (n+1) f = mass P n (fun w => branch P w f) := by
  unfold mass
  rw [paths]
  induction paths P n with
  | nil => simp
  | cons w ws ih => simp [ih,branch]

theorem revert_available {P : Mode} {w : Path} {d : Dir} (hd : available P w d) :
    available P (d :: w) (opp d) := by
  cases d <;> simpa [available,permit,opp,x,y] using hd

private theorem back_identity (d : Dir) (t u : Bool) (hd : permit t u d) :
    (directions.filter fun e => permit t u e && decide (some d ≠ some (opp e))).length =
      2*t.toNat + 2*u.toNat - 1 := by
  cases d <;> cases t <;> cases u <;> revert hd <;> decide

theorem num_choices {P : Mode} {n : ℕ} {w : Path} (hw : w ∈ paths P n) :
    (choices P w).length = Kernel.choices P (n+2) (y w) := by
  have ha : (P.rotated || decide (x w % 2 = (P.odd.toNat : ℤ))) =
      P.normal (n+2) (y w) := by
    unfold Mode.normal
    rw [x_parity hw, show ((↑(n+2) : ℤ) + y w) % 2 = (n + y w) % 2 by omega]
  cases w with
  | nil =>
    have hn := length_path hw
    simp only [List.length_nil] at hn
    have he (t u : Bool) :
        (directions.filter fun e => permit t u e && decide (none ≠ some (opp e))).length =
          2*t.toNat + 2*u.toNat := by
      cases t <;> cases u <;> decide
    rw [← hn] at ha ⊢
    unfold Kernel.choices Mode.degree
    rw [← ha, if_neg (by decide), Nat.sub_zero]
    exact he _ _
  | cons d w =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (show n ≠ 0 by have := length_path hw; simp at this; omega)
    have hd := (mem_paths.mp hw).2.1
    have hd' : available P (d :: w) d := by
      cases d <;> simpa [available,permit,x,y] using hd
    unfold Kernel.choices Mode.degree
    rw [← ha, if_pos (by omega)]
    exact back_identity d _ _ hd'

theorem branch_nil (P : Mode) (f : Path → R) : branch P [] f = full P [] f := by
  have hl (t u : Bool) :
      ((directions.filter fun e => permit t u e && decide (none ≠ some (opp e))).map
        (fun e => f [e])).sum =
      (if t then f [east] + f [west] else 0) +
        (if u then f [north] + f [south] else 0) := by
    cases t <;> cases u <;> simp [directions,permit,add_assoc]
  unfold branch extend choices
  rw [List.map_map]
  exact hl _ _

theorem branch_back {P : Mode} {d : Dir} {w : Path} (hd : available P w d)
    (f : Path → R) : full P (d :: w) f =
      branch P (d :: w) f + f (opp d :: d :: w) := by
  have hl (j : Dir) (t u : Bool) (hj : permit t u j) :
      (if t then f (east :: j :: w) + f (west :: j :: w) else 0) +
        (if u then f (north :: j :: w) + f (south :: j :: w) else 0) =
      ((directions.filter fun e => permit t u e && decide (some j ≠ some (opp e))).map
         (fun e => f (e :: j :: w))).sum + f (opp j :: j :: w) := by
    cases j <;> cases t <;> cases u <;> simp [directions,permit,opp] at hj ⊢ <;> ac_rfl
  have hd' : available P (d :: w) d := by
    cases d <;> simpa [available,permit,x,y] using hd
  unfold branch extend choices
  rw [List.map_map]
  exact hl d _ _ hd'

theorem reversal (P : Mode) (n : ℕ) (f : Path → ℚ) (c : ℚ)
    (hr : ∀ (d : Dir) (w : Path), f (opp d :: d :: w) = c * f w) :
    mass P (n+1) (fun w => full P w f) =
      mass P (n+2) f + mass P n (fun w => (Kernel.choices P (n+2) (y w) : ℚ) * (c * f w)) := by
  rw [mass_succ P (n+1) f, mass_succ P n, mass_succ P n (fun w => branch P w f),
    ← mass_add]
  apply mass_congr
  intro w hw
  unfold branch
  have hb : ((extend P w).map (fun t => full P t f)) =
      (extend P w).map (fun t => ((extend P t).map f).sum + c*f w) := by
    apply List.map_congr_left
    intro t ht
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
    rw [branch_back (mem_choices.mp hd).1, hr]
    rfl
  rw [hb, List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul,
    extend, List.length_map, num_choices hw]

end Paper.DepthCount.Walk
