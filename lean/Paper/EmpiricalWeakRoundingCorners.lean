import Paper.EmpiricalWeakRoundingCore
import Paper.EmpiricalCalibration
import Mathlib.Data.Finset.Lattice.Fold

/-!
# SM S9. From patch endpoints to intervals for circuit averages

Every product over the patch intervals is bounded by products at two
corners. This holds even for signed XEB scores. The extrema are taken
separately for each circuit before averaging over twenty circuits.
The last step rounds the two means outwards to the integer data scale.
-/

set_option autoImplicit false
namespace Paper.Empirical.WeakRounding

open Finset Paper.Empirical.Calibration
noncomputable section

variable {R : Type} [DecidableEq R] {l u x : R → ℝ}

def pick (l u : R → ℝ) (d : R → Bool) (i : R) := if d i then l i else u i

/-- A scalar multiplier allows the same induction to select the lower
and upper corners without assuming any score or product nonnegative. -/
theorem select_corner (hx : ∀ i, x i ∈ Set.Icc (l i) (u i)) (s : Finset R) (t : ℝ) :
    ∃ d : R → Bool, t * (∏ i ∈ s, x i) ≤ t * ∏ i ∈ s, pick l u d i := by
  induction s using Finset.induction_on generalizing t with
  | empty => exact ⟨fun _ => false,by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,← mul_assoc]
    obtain ⟨d,hd⟩ := ih (t*x i)
    let m := ∏ j ∈ s, pick l u d j
    have choose : ∃ q : Bool, t*x i*m ≤ t*(if q then l i else u i)*m := by
      by_cases h : 0 ≤ t*m
      · refine ⟨false,?_⟩
        simp only [Bool.false_eq_true,if_false]
        linarith only [mul_le_mul_of_nonneg_left (hx i).2 h]
      · refine ⟨true,?_⟩
        simp only [if_true]
        linarith only [mul_le_mul_of_nonpos_left (hx i).1 (le_of_not_ge h)]
    obtain ⟨q,hq⟩ := choose
    have he : (∏ j ∈ s, pick l u (Function.update d i q) j) = m := by
      refine prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp only [pick,Function.update_of_ne hji]
    refine ⟨Function.update d i q,hd.trans (hq.trans_eq ?_)⟩
    rw [prod_insert hi,he,← mul_assoc]
    simp only [pick,Function.update_self]

variable [Fintype R]

def circuitLo (l u : R → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun d : R → Bool => ∏ i, pick l u d i

def circuitHi (l u : R → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun d : R → Bool => ∏ i, pick l u d i

theorem corner_bounds (hx : ∀ i, x i ∈ Set.Icc (l i) (u i)) :
    (∏ i, x i) ∈ Set.Icc (circuitLo l u) (circuitHi l u) := by
  obtain ⟨d,hd⟩ := select_corner hx univ (-1)
  obtain ⟨e,he⟩ := select_corner hx univ 1
  simp only [neg_one_mul,neg_le_neg_iff,one_mul] at hd he
  exact ⟨(inf'_le (fun d => ∏ i, pick l u d i) (mem_univ d)).trans hd,
    he.trans (le_sup' (fun e => ∏ i, pick l u e i) (mem_univ e))⟩

theorem twenty_corners {a b v : Fin 20 → R → ℝ}
    (hv : ∀ j i, v j i ∈ Set.Icc (a j i) (b j i)) :
    twenty (fun j => ∏ i, v j i) ∈
      Set.Icc (twenty fun j => circuitLo (a j) (b j))
        (twenty fun j => circuitHi (a j) (b j)) := by
  have h (j : Fin 20) := corner_bounds (hv j)
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun j _ => (h j).1) (by norm_num),
    div_le_div_of_nonneg_right (sum_le_sum fun j _ => (h j).2) (by norm_num)⟩

variable {n : ℕ} {p q : Fin n → ℕ}

/-- Floors and ceilings are taken after averaging the products. -/
def Directed (p q : Fin n → ℕ) (a b : Fin n → ℝ) :=
  ∀ i, (p i : ℤ) = ⌊a i * scale⌋ ∧ (q i : ℤ) = ⌈b i * scale⌉

theorem within_of_directed {a b v : Fin n → ℝ} (h : Directed p q a b)
    (hv : ∀ i, v i ∈ Set.Icc (a i) (b i)) : Within p q v := by
  intro i
  have hl := Int.floor_le (a i * scale)
  have hu := Int.le_ceil (b i * scale)
  rw [← (h i).1,Int.cast_natCast] at hl
  rw [← (h i).2,Int.cast_natCast] at hu
  exact ⟨((div_le_iff₀ scale_pos).mpr hl).trans (hv i).1,
    (hv i).2.trans ((le_div_iff₀ scale_pos).mpr hu)⟩

theorem weak_products {a b v : Fin n → Fin 20 → R → ℝ}
    (h : Directed p q (fun d => twenty fun j => circuitLo (a d j) (b d j))
      (fun d => twenty fun j => circuitHi (a d j) (b d j)))
    (hv : ∀ d j i, v d j i ∈ Set.Icc (a d j i) (b d j i)) :
    Within p q (fun d => twenty fun j => ∏ i, v d j i) :=
  within_of_directed h (fun d => twenty_corners (hv d))

omit [DecidableEq R] in
theorem intact_products (z : Fin n → Fin 20 → R → ℝ)
    (h : Directed p q (fun d => twenty fun j => ∏ i, z d j i)
      (fun d => twenty fun j => ∏ i, z d j i)) :
    Within p q (fun d => twenty fun j => ∏ i, z d j i) :=
  within_of_directed h (fun _ => ⟨le_rfl,le_rfl⟩)

end
end Paper.Empirical.WeakRounding
