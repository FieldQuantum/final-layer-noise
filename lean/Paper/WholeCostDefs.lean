import Paper.BlockOrder
import Paper.BandClosure
import Paper.SingleSiteConcrete

/-!
# The whole-block estimate needed at a leaf of the single-loss comparison

The set of prescribed deletions here consists of whole blocks in different
complete past rows. The future rows and right-hand columns are recovered from
the physical target by the proof of `Paper.WholeCost.deleted`.
-/

set_option autoImplicit false

namespace Paper.WholeCost

open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.SingleSiteConcrete

noncomputable section

/-- The restricted window regime used by the scalar closure. The proof in
`Paper.WholeCost` also estimates arbitrary window lengths in the size regime
`4*w ≤ L`, without invoking the last exponential side condition. -/
def Deleted (d : ℕ) (B lam v : ℝ) : Prop :=
  ∀ (L w : ℕ), 4*w ≤ L → 12*side d ≤ L → sites L * exp (-lam/2*w) ≤ 1 →
    ∀ (T : Finset (Site L)) (i : Site L) (D : Labels), D ⊆ grid (N_of_Ld L d) →
      (∀ p ∈ D, p.1 ∈ pastRows L d w (blockOf L d i).1) →
      (∀ a ∈ D, ∀ b ∈ D, a ≠ b → a.1 ≠ b.1) →
      meanResidual L d (blockWindow T d w i)
        (oldRegion L d w (blockOf L d i).1 \ D.biUnion (blockSites L d)) i ≤
        B * (sites L * exp (-lam*w) +
          v ^ (min w ((N_of_Ld L d - ((blockOf L d i).1 + 1)) +
            (N_of_Ld L d - ((blockOf L d i).2 + 1))) + D.card))

/-- A set of unread whole blocks, indexed injectively along one coordinate. -/
structure Holes {L : ℕ} (d : ℕ) (S : Finset (Site L)) (P : Labels)
    (coord : Point → ℕ) : Prop where
  inside : P ⊆ grid (N_of_Ld L d)
  unread : ∀ x ∈ S, blockOf L d x ∉ P
  distinct : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → coord a ≠ coord b

theorem Holes.mono {L d : ℕ} {S T : Finset (Site L)} {P : Labels} {coord : Point → ℕ}
    (h : Holes d S P coord) (hT : T ⊆ S) : Holes d T P coord :=
  ⟨h.inside, fun x hx => h.unread x (hT hx), h.distinct⟩

/-- Three separately justified counts are used at each reveal, hence 1/3
of the per-witness decay exponent in the two-point estimate. -/
def discount : ℝ := exp (-(1:ℝ)/3)

theorem discount_pos : 0 < discount := exp_pos _

theorem discount_lt_one : discount < 1 := exp_lt_one_iff.mpr (by norm_num)

theorem discount_pow (m : ℕ) : discount ^ m = exp (-(1:ℝ)/3 * m) := by
  rw [discount, ← exp_nat_mul, mul_comm]

/-- The distance rate of SM S4 for the concrete two-point estimate. -/
def rate (d : ℕ) : ℝ := 1 / (2 * (side d : ℝ))

theorem rate_pos {d : ℕ} (hd : 1 ≤ d) : 0 < rate d := by
  have hside : 0 < (side d : ℝ) := by exact_mod_cast side_pos hd
  unfold rate
  positivity

/-- Cost of distance for a single reveal. -/
def distance (L d w : ℕ) : ℝ :=
  16 * exp 1 * ((N_of_Ld L d : ℝ)^2 * exp (-((w:ℝ) / side d - 1)))

theorem distance_nonneg (L d w : ℕ) : 0 ≤ distance L d w := by
  unfold distance
  positivity

/-- Constant uniform over grid sizes, target locations, windows and masks. -/
def bound (d : ℕ) : ℝ :=
  2 + 16 * exp 1 * (exp 1 + 1 + (side d : ℝ)^2 / (1-discount))

theorem bound_two (d : ℕ) : 2 ≤ bound d := by
  have h := sub_pos.mpr discount_lt_one
  exact le_add_of_nonneg_right (by positivity)

theorem bound_nonneg (d : ℕ) : 0 ≤ bound d := (by norm_num : (0:ℝ) ≤ 2).trans (bound_two d)

end
end Paper.WholeCost
