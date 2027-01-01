import Paper.GroupOrder
import BandNoiseAudit

/-!
# Physical shape and corner sum for group grids (SM S11)
-/

set_option autoImplicit false
namespace Paper.GroupOrder
open Finset FinalLayer
noncomputable section
variable {L N D w k : ℕ}

/-- Shape inequalities for the actual grid. In the scalar argument D²
is used as a common majorant for a block's side length and area. -/
theorem physical_rows (P : Partition L N D) (hk : k < N)
    (hw : 4 * w ≤ L) (hbig : 12 * D ≤ L) :
    (L : ℝ)^2 ≤ (D : ℝ)^2 * (N : ℝ)^2 ∧
    (L : ℝ) ≤ (D : ℝ)^2 * N ∧
    (1 / (2 * (D : ℝ))) * N ≤ ((outsideRows P w k).card : ℝ) := by
  have hN : 1 ≤ N := by omega
  have hwidth := rowStart_le P N
  rw [rowStart_end P] at hwidth
  have hsize : N ≤ L := (grid_bounds P).1
  have hcover : L ≤ D * (outsideRows P w k).card + w + 3 * D := by
    have := complete_rows_cover P hk w
    omega
  have hD := P.positive
  apply BandAudit.physical_rows (w := (w : ℝ))
  · exact_mod_cast side_pos P
  · positivity
  · exact_mod_cast hsize
  · exact_mod_cast hwidth
  · exact_mod_cast hw
  · exact_mod_cast hbig
  · exact_mod_cast hcover

theorem pastCount_lower (P : Partition L N D) (hw : 4 * w ≤ L) (hbig : 12 * D ≤ L)
    (f : ℕ) (hf : f < N) :
    (1 / (2 * (D : ℝ))) * N ≤ ((f + pastCount P w f : ℕ) : ℝ) := by
  have hk : N - (f + 1) < N := by omega
  have h := (physical_rows P hk hw hbig).2.2
  rw [outsideRows_card, show N - (N - (f + 1) + 1) = f by omega,
    Nat.add_comm (pastRows _ _ _).card] at h
  exact h

/-- BandAudit's scalar sum specialized to n = L², the actual block side
bound, and the complete past rows counted from the physical window. -/
theorem sum_target_bounds {γ a c B : ℝ} (err : ℕ → ℕ → ℝ)
    (P : Partition L N D) (hw : 4 * w ≤ L) (hbig : 12 * D ≤ L)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (ha : 0 ≤ a) (ha1 : a < 1)
    (hc : 0 < c) (hrate : 2 * c * (D : ℝ)^2 ≤ (1-a) * (1 / (2 * (D : ℝ))) / 2)
    (hB : 0 ≤ B)
    (he : ∀ f < N, ∀ t < N,
      err f t ≤ B * BandAudit.capMean a (1-(1-γ)^N) (pastCount P w f) f t w) :
    (∑ f ∈ range N, ∑ t ∈ range N, err f t) ≤
      B * ((N : ℝ)^2 * a^w +
        (Real.exp (-c*w) + Real.exp (-c*((L^2 : ℕ)*γ))) *
        (1/(1-Real.exp (-(1-a)/2)))^2) := by
  have hN := grid_nonempty P hbig
  obtain ⟨hn, hL, _⟩ := physical_rows P (show 0 < N from hN) hw hbig
  exact BandAudit.sum_target_bounds (pastCount P w) err hg hg1 ha ha1
    (by positivity) hc hrate hL (by simpa only [Nat.cast_pow] using hn)
    (by omega) (pastCount_lower P hw hbig) hB he

/-- Grid, size, width and cover fields for the scalar closure, uniformly in f. -/
theorem grid_shape (P : Partition L N D) (hbig : 12 * D ≤ L) (w : ℕ) :
    0 < N ∧ N ≤ L ∧
    (L : ℝ) ≤ (D : ℝ) * N ∧
    ∀ f < N, (L : ℝ) ≤ (D : ℝ) * ((f + pastCount P w f : ℕ) : ℝ) +
      w + 3 * (D : ℝ) := by
  have hN := grid_nonempty P hbig
  refine ⟨hN, (grid_bounds P).1, ?_, ?_⟩
  · have h := rowStart_le P N
    rw [rowStart_end P] at h
    exact_mod_cast h
  intro f hf
  have hk : N - (f + 1) < N := by omega
  have h := complete_rows_cover P hk w
  rw [outsideRows_card, show N - (N - (f + 1) + 1) = f by omega,
    Nat.add_comm (pastRows _ _ _).card] at h
  have hb : L ≤ D * (f + pastCount P w f) + w + 3 * D := by
    unfold pastCount
    omega
  exact_mod_cast hb

end
end Paper.GroupOrder
