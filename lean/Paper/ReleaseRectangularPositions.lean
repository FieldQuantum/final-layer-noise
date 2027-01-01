import Paper.ReleaseRectangularCost

/-!
# SM S11, comparing dense cut estimates across target positions

One can price the geometric peak at every target of the unmasked strip,
including clipped windows near the top and bottom boundaries. At depth
six on 24 by 8 this sum is larger than the two-row proxy at window three
and smaller at window four. Both quantities are estimates within the
same dense-entry convention, with no claim about an implementation.
-/

set_option autoImplicit false
namespace Paper.ReleaseRectangular
open Finset Paper.Empirical.Cuts Paper.ReviewIterate.Windows
noncomputable section

/-- Site (r,j) with the current row revealed through column j. -/
def siteQuery (C r j w : ℕ) : Active :=
  fun i k => j < C ∧ k < C ∧ r-w ≤ i ∧ (i < r ∨ (i = r ∧ k ≤ j))

def sitePeak (H C r j w : ℕ) (vs : List Bool) : ℕ :=
  (range (C-1)).sup fun c => 4 * count H C c (siteQuery C r j w) vs

/-- Moving the target within the row does not change the peak. Every
prefix contains column zero, which still attains the maximum. -/
theorem site_peak {H C r j : ℕ} (hC : 2 ≤ C) (hr : r < H) (hj : j < C)
    (w : ℕ) (vs : List Bool) :
    sitePeak H C r j w vs = peak H C r w vs := by
  have hp : Profile H (siteQuery C r j w) ⟨r-w,r⟩ := by
    refine ⟨Nat.sub_le _ _,hr,?_,?_⟩
    · intro i k h
      simp only [siteQuery,Span.has] at *
      omega
    · intro i h
      simp only [siteQuery,Span.has,hj,true_and] at *
      omega
  obtain ⟨hu,he⟩ := counts hp C vs
  rw [peak_eq hC hr]
  refine le_antisymm (Finset.sup_le fun c _ => Nat.mul_le_mul_left 4 (hu c)) ?_
  rw [← he]
  exact le_sup (f := fun c => 4 * count H C c (siteQuery C r j w) vs)
    (mem_range.mpr (by omega : 0 < C-1))

/-- Two updates at eight real FLOPs per entry, separately at each target. -/
def positionWork (H C w : ℕ) (vs : List Bool) : ℝ :=
  ↑(16 * ∑ r ∈ range H, ∑ j ∈ range C, (2:ℕ)^sitePeak H C r j w vs)

def rowSum (H w : ℕ) (vs : List Bool) :=
  ∑ r ∈ range H, (2:ℕ)^(4 * sumRows H ⟨r-w,r⟩ vs)

theorem sum_rows {C : ℕ} (hC : 2 ≤ C) (H w : ℕ) (vs : List Bool) :
    positionWork H C w vs = ↑(16 * C * rowSum H w vs) := by
  unfold positionWork rowSum
  rw [mul_assoc]
  congr 2
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have ht := mem_range.mp hr
  calc
    _ = ∑ _j ∈ range C, (2:ℕ)^(4 * sumRows H ⟨r-w,r⟩ vs) := by
      exact sum_congr rfl fun j hj => by rw [site_peak hC ht (mem_range.mp hj),peak_eq hC ht]
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

private theorem data :
    rowSum 24 3 [false,true] = 2546469215145984 ∧
    rowSum 24 4 [false,true] = 81101077461602304 := by
  decide +kernel

/-- Even in the regime H > w+2d the bulk proxy is neither a general
upper nor a general lower bound on this sum over positions. -/
theorem comparison :
    let A := positionWork 24 8 3 [false,true] / work 192 3
    let B := positionWork 24 8 4 [false,true] / work 192 4
    6.031 < A ∧ A < 6.032 ∧ 0.750 < B ∧ B < 0.751 := by
  dsimp only
  rw [sum_rows (by decide : 2 ≤ 8),sum_rows (by decide : 2 ≤ 8),data.1,data.2]
  norm_num [work]

end
end Paper.ReleaseRectangular
