import Paper.EffectPivot
import Paper.PivotApprox
import Paper.RotationTableDefs

/-!
# Four integer inputs for a local effect

Each integer is in units of 2⁻ᵇ. The two diagonal entries are real and
only one off-diagonal entry is supplied. Rounding is allowed on either
side of the true entry. A comparison of integers chooses the small-gap
branch. The choice can therefore be made at a tie.
-/

set_option autoImplicit false
namespace Paper.EffectPrecision
open Finset Matrix Real FinalLayer
open Paper.Circuit Paper.ChannelsConcrete Paper.RotationTable

structure Code where
  a : ℤ
  b : ℤ
  x : ℤ
  y : ℤ
  deriving DecidableEq

namespace Code

def rad (H : Code) : ℕ := ((H.a-H.b)^2 + 4*(H.x^2+H.y^2)).toNat

def high (H : Code) : ℤ := (H.a + H.b + (Nat.sqrt H.rad : ℤ)) / 2
def low (H : Code) : ℤ := (H.a + H.b - (Nat.sqrt H.rad : ℤ)) / 2

theorem low_le_high (H : Code) : H.low ≤ H.high := by
  unfold high low
  omega

/-- Interchange the two columns when the larger diagonal was in position one. -/
def swapCode (z : SingleCode) : SingleCode := fun i j => z i (1-j)

def forward (r : ℕ) (t x y : ℤ) : SingleCode :=
  let z := PivotApprox.approx r t x y
  fun i j => if i = j then (z.1, 0) else
    if i = 0 then (z.2.1, z.2.2) else (-z.2.1, z.2.2)

def rotation (H : Code) (r : ℕ) : SingleCode :=
  if H.rad ≤ 64 then identityCode r else
  if H.b ≤ H.a then forward r (H.a-H.b) H.x H.y
  else swapCode (forward r (H.b-H.a) H.x (-H.y))

noncomputable section

def off (x y : ℤ) : ℂ := ⟨x,y⟩

def raw (H : Code) : Mat Qubit := herm H.a H.b (off H.x H.y)
def matrix (H : Code) (k : ℕ) := ((((2:ℝ)^k)⁻¹ : ℝ) : ℂ) • H.raw
def gap (H : Code) : ℝ := Real.sqrt (H.rad : ℝ)
def plus (H : Code) : ℝ := (H.a + (H.b:ℝ) + H.gap)/2
def minus (H : Code) : ℝ := (H.a + (H.b:ℝ) - H.gap)/2

theorem off_sq (x y : ℤ) : ‖off x y‖^2 = (x:ℝ)^2 + (y:ℝ)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [off, sq]

theorem rad_real (H : Code) :
    (H.rad : ℝ) = ((H.a:ℝ)-H.b)^2 + 4*((H.x:ℝ)^2 + (H.y:ℝ)^2) := by
  unfold rad
  have h : 0 ≤ (H.a-H.b)^2 + 4*(H.x^2+H.y^2) := by positivity
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
  push_cast
  rfl

theorem gap_sq (H : Code) : H.gap ^ 2 = (H.rad:ℝ) :=
  Real.sq_sqrt (by positivity)

theorem gap_fwd (H : Code) :
    H.gap = PivotApprox.gap (H.a-H.b) H.x H.y := by
  rw [gap, rad_real, PivotApprox.gap, Int.cast_sub]

theorem gap_rev (H : Code) :
    H.gap = PivotApprox.gap (H.b-H.a) H.x (-H.y) := by
  rw [gap, rad_real, PivotApprox.gap, Int.cast_sub, Int.cast_neg, neg_sq, sub_sq_comm]

theorem sorted (H : Code) : H.minus ≤ H.plus := by
  unfold minus plus gap
  linarith [Real.sqrt_nonneg (H.rad:ℝ)]

variable {t x y : ℤ}

theorem length_sq (t x y : ℤ) :
    (PivotApprox.length t x y)^2 = (PivotApprox.top t x y)^2 + 4*‖off x y‖^2 := by
  rw [PivotApprox.length, off_sq, Real.sq_sqrt (by positivity)]

def directed (t x y : ℤ) (ht : 0 ≤ t) (hg : 0 < PivotApprox.gap t x y) : Gate Qubit :=
  turn (PivotApprox.top t x y) (off x y) (PivotApprox.length t x y)
    (zero_lt_one.trans_le (PivotApprox.length_one ht hg)) (length_sq _ _ _)

theorem directed_spec {a b : ℤ} (h : b ≤ a) (hg : 0 < PivotApprox.gap (a-b) x y) :
    let g := PivotApprox.gap (a-b) x y
    herm a b (off x y) = spectral (directed (a-b) x y (sub_nonneg.mpr h) hg)
      (((a:ℝ)+b+g)/2) (((a:ℝ)+b-g)/2) := by
  intro g
  apply turn_spec
  · rw [PivotApprox.top, Int.cast_sub, ← add_sub_assoc]
  · unfold g
    rw [off_sq, PivotApprox.gap, Int.cast_sub, Real.sq_sqrt (by positivity)]

theorem zero_gap (H : Code) (h : ¬0 < H.gap) :
    H.raw = spectral 1 H.plus H.minus := by
  have h0 : H.gap = 0 := le_antisymm (not_lt.mp h) (Real.sqrt_nonneg _)
  have he := H.gap_sq
  rw [h0, H.rad_real, ← off_sq] at he
  have ha : (H.a:ℝ) = H.b := by nlinarith [sq_nonneg ‖off H.x H.y‖]
  have hz : ‖off H.x H.y‖ = 0 := by rw [ha] at he; nlinarith
  rw [raw, plus, minus, h0, ha, norm_eq_zero.mp hz, add_zero, sub_zero,
    show ((H.b:ℝ)+H.b)/2 = H.b by ring]
  exact scalar_spec _

def basisExact (H : Code) : Gate Qubit :=
  if hg : 0 < H.gap then
    if h : H.b ≤ H.a then
      directed (H.a-H.b) H.x H.y (sub_nonneg.mpr h) (H.gap_fwd ▸ hg)
    else
      directed (H.b-H.a) H.x (-H.y) (by omega) (H.gap_rev ▸ hg) * pauliXGate
  else 1

def basis (H : Code) : Gate Qubit :=
  if H.rad ≤ 64 then 1 else H.basisExact

theorem off_conj (x y : ℤ) : star (off x y) = off x (-y) := by
  apply Complex.ext <;> simp [off]

theorem raw_spec (H : Code) :
    H.raw = spectral H.basisExact H.plus H.minus := by
  unfold basisExact
  split
  · rename_i hg
    split
    · rename_i h
      simpa only [raw,plus,minus,← H.gap_fwd] using
        (directed_spec (x := H.x) (y := H.y) h (H.gap_fwd ▸ hg))
    · rename_i h
      apply flip_spec
      rw [off_conj]
      simpa only [plus,minus,← H.gap_rev, add_comm (H.a:ℝ) (H.b:ℝ)] using
        (directed_spec (x := H.x) (y := -H.y) (le_of_not_ge h) (H.gap_rev ▸ hg))
  · exact H.zero_gap ‹_›

theorem matrix_spec (H : Code) (k : ℕ) :
    H.matrix k = spectral H.basisExact (H.plus / 2^k) (H.minus / 2^k) := by
  rw [matrix, H.raw_spec, spectral_scale]

theorem small_iff (H : Code) (k : ℕ) :
    H.rad ≤ 64 ↔ H.plus / 2^k - H.minus / 2^k ≤ (16 / 2^k)/2 := by
  have hh : 0 ≤ H.gap := Real.sqrt_nonneg _
  rw [← sub_div, show H.plus - H.minus = H.gap by unfold plus minus; ring,
    show ((16:ℝ) / 2^k)/2 = 8 / 2^k by ring, div_le_div_iff_of_pos_right (by positivity)]
  rw [show H.rad ≤ 64 ↔ (H.rad:ℝ) ≤ 64 by norm_cast]
  constructor <;> intro h <;> nlinarith [H.gap_sq]

end
end Code
end Paper.EffectPrecision
