import Paper.RotationTableArithmetic
import Paper.OracleInputBuild

/-!
# Absorbing output rotations from finite oracle replies

The required matrix at each occurrence of a two-qubit gate is obtained
from its given approximation and those of the rotations at its endpoints.
Untouched endpoints use an exactly represented identity. No oracle for the
already rotated gate or exact comparison against a rounding boundary is used.
-/

set_option autoImplicit false
namespace Paper.RotationTable
open Finset FinalLayer Paper.Circuit Paper.HaarMeasure Paper.IntegerQuery
open Paper.GatePrecision Paper.FinitePrecision Paper.OracleInput
open scoped Kronecker
noncomputable section

variable {r L d : ℕ}

/-- The two lifts on the same occurrence are exactly one tensor product. -/
theorem rotated_entry (A B : Gate Qubit) (U : Gate EdgeSpace) (a b : EdgeSpace) :
    (liftLeft A * liftRight B * U).val a b =
      ∑ c : EdgeSpace, A.val a.1 c.1 * B.val a.2 c.2 * U.val c b := by
  change (((A.val ⊗ₖ (1 : Mat Qubit)) * ((1 : Mat Qubit) ⊗ₖ B.val)) * U.val) a b = _
  rw [← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_apply]
  rfl

/-- A three-factor telescoping bound. Only the two leading approximants
need a norm bound in this direction of telescoping. -/
theorem triple_error {a b c x y z : ℂ} {δ : ℝ}
    (ha : ‖a - x‖ ≤ δ) (hb : ‖b - y‖ ≤ δ) (hc : ‖c - z‖ ≤ δ)
    (hB : ‖b‖ ≤ 1) (hC : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    ‖a * b * c - x * y * z‖ ≤ 7 * δ := by
  have hd := (norm_nonneg _).trans ha
  have h₁ : ‖(a - x) * b * c‖ ≤ δ * 1 * 1 := by
    rw [norm_mul, norm_mul]
    gcongr
  have h₂ : ‖x * (b - y) * c‖ ≤ 2 * δ * 1 := by
    rw [norm_mul, norm_mul]
    gcongr
  have h₃ : ‖x * y * (c - z)‖ ≤ 2 * 2 * δ := by
    rw [norm_mul, norm_mul]
    gcongr
  rw [show a * b * c - x * y * z =
    (a - x) * b * c + x * (b - y) * c + x * y * (c - z) by ring]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

/-- All four summands in the accumulated numerator, prior to rescaling. -/
theorem product_error {A B : Gate Qubit} {U : Gate EdgeSpace}
    {x y : SingleCode} {z : Code}
    (hx : SingleClose r A x) (hy : SingleClose r B y) (hz : Close r U z)
    (a b : EdgeSpace) :
    ‖(liftLeft A * liftRight B * U).val a b -
      scaled (3*(r+1)) (numerator x y z a b)‖ ≤ 28 * (1 / (2 : ℝ)^r) := by
  rw [rotated_entry, numerator_eq, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _c : EdgeSpace, 7 * (1 / (2 : ℝ)^r) := by
      apply sum_le_sum
      intro c _
      exact triple_error (hx a.1 c.1) (hy a.2 c.2) (hz c b)
        (unitary_entry_norm_le_one B _ _) (unitary_entry_norm_le_one U _ _)
        (hx.norm _ _) (hy.norm _ _)
    _ = _ := by
      simp only [sum_const, card_univ, EdgeSpace, Qubit, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

/-- Approximation and nearest rounding fit together in the requested error. -/
theorem guard_budget (r : ℕ) :
    28 * (1 / (2 : ℝ)^(r+10)) + 1 / 2^(r+1) ≤ 1 / 2^r := by
  rw [pow_add (2 : ℝ) r 10, pow_succ (2 : ℝ) r]
  rw [mul_comm ((2 : ℝ)^r) ((2 : ℝ)^10), mul_comm ((2 : ℝ)^r) 2,
    div_mul_eq_div_div, div_mul_eq_div_div, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num

theorem rotate_close {A B : Gate Qubit} {U : Gate EdgeSpace}
    {x y : SingleCode} {z : Code}
    (hx : SingleClose (r+10) A x) (hy : SingleClose (r+10) B y)
    (hz : Close (r+10) U z) :
    Close r (liftLeft A * liftRight B * U) (rotate r x y z) := by
  intro a b
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (scaled (3*(r+11)) (numerator x y z a b)) _).trans
  exact (add_le_add (product_error hx hy hz a b)
    (reduce_error r (numerator x y z a b))).trans (guard_budget r)

private theorem choose_close {A : Gate Qubit} {x : SingleCode}
    (h : SingleClose r A x) (P : Prop) [Decidable P] :
    SingleClose r (if P then A else 1) (if P then x else identityCode r) := by
  by_cases hP : P
  · simpa only [if_pos hP] using h
  · simpa only [if_neg hP] using identity_close r

/-- Correctness for every physical gate occurrence, including the case
where both endpoint rotations have to be applied to the same gate. -/
theorem answers {U : Gates L d} {z : Input L d}
    {W : Site L → Gate Qubit} {w : Site L → SingleCode}
    (hU : Answers U (r+10) z) (hW : ∀ v, SingleClose (r+10) (W v) (w v))
    (htouch : ∀ v, (touchingIndices (circuitEdges L d) v).Nonempty) :
    Answers (fun k => absorbFactor (circuitEdges L d) htouch W k * U k)
      r (prepare r htouch w z) := by
  intro k
  let e := (circuitEdges L d).get k
  exact rotate_close
    (choose_close (hW e.1) (lastGate (circuitEdges L d) e.1 (htouch e.1) = k))
    (choose_close (hW e.2) (lastGate (circuitEdges L d) e.2 (htouch e.2) = k)) (hU k)

/-- The resulting integer table satisfies the input contract for the
ordinary window sampler, without a separate touching assumption. -/
theorem build_accurate (hL : 2 ≤ L) (hd : 2 ≤ d)
    {U : Gates L d} {z : Input L d} {W : Site L → Gate Qubit} {w : Site L → SingleCode}
    (hU : Answers U (r+10) z) (hW : ∀ v, SingleClose (r+10) (W v) (w v)) :
    let htouch := circuitEdges_touching_nonempty hL hd
    Accurate (fun k => absorbFactor (circuitEdges L d) htouch W k * U k)
      r (build (prepare r htouch w z)) :=
  OracleInput.build_accurate (answers hU hW (circuitEdges_touching_nonempty hL hd))

end
end Paper.RotationTable
