import Paper.OracleInput

/-!
# Integer tables for absorbing approximated output rotations

Each complex entry is a pair of signed integers. All three inputs to an
entry of (A ⊗ B)U use the same dyadic scale. Accumulation is exact, followed
by a single nearest-integer rounding per real component.
-/

set_option autoImplicit false
namespace Paper.RotationTable
open Finset FinalLayer Paper.Circuit Paper.HaarMeasure Paper.IntegerQuery
open Paper.GatePrecision Paper.FinitePrecision Paper.OracleInput

abbrev SingleCode := Qubit → Qubit → Pair

/-- Identity at the input scale. Used when this occurrence is not the last
gate touching a wire. -/
def identityCode (r : ℕ) : SingleCode :=
  fun a b => if a = b then (2^(r+1), 0) else (0, 0)

/-- Nearest integer division by twice the positive half-step h.
Euclidean division rounds a tie towards the larger integer, also for negatives. -/
def nearest (h t : ℤ) : ℤ := (t + h) / (2*h)

/-- Input scale 2^(r+11) cubed and output scale 2^(r+1) give a ratio
2^(2r+32). The addition for nearest integer rounding is half of that. -/
def reduce (r : ℕ) (t : Pair) : Pair :=
  (nearest (2^(2*r+31)) t.1, nearest (2^(2*r+31)) t.2)

/-- Exact numerator of one output entry before rescaling. -/
def numerator (x y : SingleCode) (z : Code) (a b : EdgeSpace) : Pair :=
  ∑ c : EdgeSpace, IntegerQuery.mul (IntegerQuery.mul (x a.1 c.1) (y a.2 c.2)) (z c b)

/-- Compute all sixteen entries using only integer arithmetic. -/
def rotate (r : ℕ) (x y : SingleCode) (z : Code) : Code :=
  fun a b => reduce r (numerator x y z a b)

variable {L d r : ℕ}

/-- One integer circuit table. The choice of which rotations to insert
depends only on the list of edges. -/
def prepare (r : ℕ)
    (htouch : ∀ v, (touchingIndices (circuitEdges L d) v).Nonempty)
    (w : Site L → SingleCode) (z : Input L d) : Input L d := fun k =>
  let e := (circuitEdges L d).get k
  rotate r
    (if lastGate (circuitEdges L d) e.1 (htouch e.1) = k then w e.1 else identityCode (r+10))
    (if lastGate (circuitEdges L d) e.2 (htouch e.2) = k then w e.2 else identityCode (r+10))
    (z k)

noncomputable section

/-- Exact semantics of a pair with b fractional bits. -/
def scaled (b : ℕ) (t : Pair) : ℂ :=
  ⟨t.1 / (2 : ℝ)^b, t.2 / (2 : ℝ)^b⟩

/-- The same extra fractional bit per component as in `GatePrecision.coeff`. -/
def decoded (r : ℕ) (t : Pair) : ℂ := scaled (r+1) t

def SingleClose (r : ℕ) (W : Gate Qubit) (z : SingleCode) : Prop :=
  ∀ a b, ‖W.val a b - decoded r (z a b)‖ ≤ 1 / (2 : ℝ)^r

theorem singleClose_of_components {W : Gate Qubit} {z : SingleCode}
    (hre : ∀ a b, |(W.val a b).re - (z a b).1 / (2 : ℝ)^(r+1)| ≤ 1 / 2^(r+1))
    (him : ∀ a b, |(W.val a b).im - (z a b).2 / (2 : ℝ)^(r+1)| ≤ 1 / 2^(r+1)) :
    SingleClose r W z := by
  intro a b
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  apply (add_le_add (hre a b) (him a b)).trans
  rw [pow_succ]
  exact le_of_eq (by field_simp; ring)

theorem identity_exact (r : ℕ) (a b : Qubit) :
    decoded r (identityCode r a b) = (1 : Gate Qubit).val a b := by
  change _ = (1 : Mat Qubit) a b
  by_cases h : a = b <;> apply Complex.ext <;>
    simp [decoded, scaled, identityCode, h, Matrix.one_apply]

theorem identity_close (r : ℕ) : SingleClose r 1 (identityCode r) := by
  intro a b
  rw [identity_exact, sub_self, norm_zero]
  positivity

theorem SingleClose.norm {W : Gate Qubit} {z : SingleCode} (h : SingleClose r W z)
    (a b : Qubit) : ‖decoded r (z a b)‖ ≤ 2 := by
  have he := (abs_norm_sub_norm_le _ _).trans (h a b)
  have h₁ : 1 / (2 : ℝ)^r ≤ 1 := (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (by norm_num)
  linarith [(abs_le.mp he).1, unitary_entry_norm_le_one W a b]

end
end Paper.RotationTable
