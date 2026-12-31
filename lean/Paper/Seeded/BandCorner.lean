import Paper.Seeded.BandGeometry
import Paper.Seeded.BandTail

/-!
# Summing the corner weight over the physical square lattice

The last summation in the arXiv supplement, §S4D (sm:bands), uses the
distances f and t of a *block* to the bottom and right sides respectively.
A pointwise estimate, however, is indexed by physical targets. Grouping
sites over (f,t) before applying the geometric series avoids a factor L².
-/

set_option autoImplicit false
namespace Paper.Seeded.BandCorner

open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.CoarseGrid Paper.Seeded.BandGeometry

noncomputable section

variable {L d : ℕ}

/-- Bound any nonnegative weight of (f,t) with the multiplicity of the
actual balanced blocks of the circuit. -/
theorem sum_by_corner (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (g : ℕ → ℕ → ℝ) (hg : ∀ f t, 0 ≤ g f t) :
    (∑ i : Site L, g (futureCount d i) (rightCount d i)) ≤
      (blockCap d : ℝ) *
        ∑ f ∈ range (N_of_Ld L d), ∑ t ∈ range (N_of_Ld L d), g f t := by
  let q : Site L → Point := fun i => (futureCount d i, rightCount d i)
  have hq : ∀ i ∈ (univ : Finset (Site L)), q i ∈ grid (N_of_Ld L d) := by
    intro i _
    exact grid_mem.mpr ⟨futureCount_lt hd hN i, rightCount_lt hd hN i⟩
  calc
    _ = ∑ v ∈ grid (N_of_Ld L d), ∑ i ∈ univ.filter (fun i => q i = v), g v.1 v.2 :=
      (sum_fiberwise_of_maps_to' hq (fun v => g v.1 v.2)).symm
    _ ≤ ∑ v ∈ grid (N_of_Ld L d), (blockCap d : ℝ) * g v.1 v.2 := by
      apply sum_le_sum
      rintro ⟨f,t⟩ _
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hg _ _)
      exact_mod_cast (show (univ.filter (fun i => q i = (f,t))).card ≤ blockCap d by
        simpa only [q, Prod.mk.injEq] using count_fiber_bound hd hN f t)
    _ = _ := by rw [← mul_sum, grid, sum_product]

/-- Summable physical weights, uniform in L and in the number of bands. -/
theorem corner_sum (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    (∑ i : Site L, x ^ futureCount d i * x ^ rightCount d i) ≤
      (blockCap d : ℝ) * (1 / (1 - x)) ^ 2 := by
  have h := sum_by_corner hd hN (fun f t => x^f * x^t)
    (fun f t => mul_nonneg (pow_nonneg hx f) (pow_nonneg hx t))
  exact h.trans (mul_le_mul_of_nonneg_left (BandTail.corner_sum hx hx' _) (Nat.cast_nonneg _))

end

end Paper.Seeded.BandCorner
