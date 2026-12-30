import Paper.EmpiricalCuts
import Paper.EmpiricalFit

/-!
# Main Figure 4a: parity-averaged interior cut width

A pair of consecutive rows away from the top and bottom sees both
parities of the vertical matchings. The mean below averages their
peak geometric cut widths in binary legs. The final two identities
describe the plotted interpolation between *integer* window widths.
-/

set_option autoImplicit false
namespace Paper.Empirical.Cuts

open Paper.Empirical.Fit

variable {L r w u v : ℕ}

/-- Together the two vertical expansions of a full window have exactly
twice `w + 4` active rows. Neither expansion is clipped. -/
theorem pair_sizes (hw : w+1 ≤ r) (hr : r+4 ≤ L) :
    (spanBefore L true ⟨r-w,r⟩).size + (spanBefore L true ⟨r+1-w,r+1⟩).size =
      2*(w+4) := by
  rw [pair_span (s:=⟨r-w,r⟩) (by dsimp; omega),
      pair_span (s:=⟨r+1-w,r+1⟩) (by dsimp; omega)]
  simp only [Span.size]
  omega

theorem width_sum_four (hw : w+1 ≤ r) (hr : r+4 ≤ L) :
    width L r w [true] + width L (r+1) w [true] = 2*(16+4*w) := by
  rw [width_eq (by omega : 2 ≤ L) (by omega : r < L),
      width_eq (by omega : 2 ≤ L) (by omega : r+1 < L)]
  simp only [sumRows,add_zero]
  have := pair_sizes hw hr
  omega

theorem width_sum_six (hw : w+1 ≤ r) (hr : r+4 ≤ L) :
    width L r w [false,true] + width L (r+1) w [false,true] = 2*(20+8*w) := by
  have hf (s : Span) : spanBefore L false s = s := rfl
  rw [width_eq (by omega : 2 ≤ L) (by omega : r < L),
      width_eq (by omega : 2 ≤ L) (by omega : r+1 < L)]
  simp only [sumRows,hf,add_zero]
  have := pair_sizes hw hr
  simp only [Span.size] at this ⊢
  omega

noncomputable def parityMean (L r w : ℕ) (vs : List Bool) : ℝ :=
  ((width L r w vs + width L (r+1) w vs : ℕ) : ℝ) / 2

theorem parity_four (hw : w+1 ≤ r) (hr : r+4 ≤ L) :
    parityMean L r w [true] = 16+4*(w:ℝ) := by
  rw [parityMean,width_sum_four hw hr]
  push_cast
  ring

theorem parity_six (hw : w+1 ≤ r) (hr : r+4 ≤ L) :
    parityMean L r w [false,true] = 20+8*(w:ℝ) := by
  rw [parityMean,width_sum_six hw hr]
  push_cast
  ring

theorem parity_interpolate_four (hu : u+1 ≤ r) (hv : v+1 ≤ r) (hr : r+4 ≤ L)
    (y₀ y₁ target : ℝ) :
    interpolate (parityMean L r u [true]) (parityMean L r v [true]) y₀ y₁ target =
      16 + 4 * interpolate u v y₀ y₁ target := by
  rw [parity_four hu hr,parity_four hv hr]
  unfold interpolate
  ring

theorem parity_interpolate_six (hu : u+1 ≤ r) (hv : v+1 ≤ r) (hr : r+4 ≤ L)
    (y₀ y₁ target : ℝ) :
    interpolate (parityMean L r u [false,true]) (parityMean L r v [false,true]) y₀ y₁ target =
      20 + 8 * interpolate u v y₀ y₁ target := by
  rw [parity_six hu hr,parity_six hv hr]
  unfold interpolate
  ring

end Paper.Empirical.Cuts
