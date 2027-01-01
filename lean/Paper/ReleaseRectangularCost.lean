import Paper.ReleaseRectangularCuts
import Paper.ReleaseCliffordBulk

/-!
# SM S11, the 26 plotted cost proxies on finite rectangles

The data use 24 rows by 8 columns and 16 rows by 6 columns. Choose the
third and second rows from the bottom. Both rows attain the parity formula
at every bracketing width used by a plotted center or either error bar.
The operation model still uses a geometric mean for two representative
rows. This says nothing about a sum over all target positions or measured
runtime.
-/

set_option autoImplicit false
namespace Paper.ReleaseRectangular
open Paper.Empirical.Fit Paper.ReviewIterate.Windows Paper.ReleaseClifford.Bulk
noncomputable section

def height (n : ℕ) := if n = 192 then 24 else 16
def columns (n : ℕ) := if n = 192 then 8 else 6
def depth (n : ℕ) := if n = 192 then 6 else 4
def first (n : ℕ) := height n - 3

def model (n : ℕ) (x : ℝ) := if n = 192 then 20 + 8*x else 16 + 4*x

def legs (n r w : ℕ) : ℝ := peak (height n) (columns n) r w (layers n)

/-- A common pair of actual row indices for all admissible widths. -/
theorem pair {n w : ℕ} (hn : n = 96 ∨ n = 192) (hw : w+4 ≤ height n) :
    (legs n (first n) w + legs n (first n+1) w)/2 = model n w := by
  have hc : 2 ≤ columns n := by unfold columns; split <;> decide
  have ho : first n % 2 = 1 := by unfold first height; split <;> decide
  have h := parity hc (show w+1 ≤ first n by unfold first; omega)
    (show first n+3 ≤ height n by unfold first; omega) ho
  rcases hn with rfl | rfl
  · have he : legs 96 (first 96) w + legs 96 (first 96+1) w = (2:ℝ)*(16+4*w) := by
      unfold legs layers
      rw [if_neg (by decide : 96 ≠ 192)]
      exact_mod_cast h.1
    rw [he, model, if_neg (by decide : 96 ≠ 192)]
    ring
  · have he : legs 192 (first 192) w + legs 192 (first 192+1) w = (2:ℝ)*(20+8*w) := by
      unfold legs layers
      rw [if_pos rfl]
      exact_mod_cast h.2
    rw [he, model, if_pos rfl]
    ring

variable {t : Trial}

/-- Both endpoints, including the upper endpoint of the last plotted
18-to-20 segment, are tested for each of the three curves. -/
abbrev Fits (t : Trial) (s : Shift) :=
  (t.left s).w+4 ≤ height t.n ∧ (t.right s).w+4 ≤ height t.n

theorem widths : ∀ t ∈ accepted, (t.n = 96 ∨ t.n = 192) ∧
    Fits t .minus ∧ Fits t .center ∧ Fits t .plus := by
  decide +kernel

/-- Use the same clamp as the window fit. Interpolation is only used
between distinct widths. -/
def exponent (t : Trial) (s : Shift) (r : ℕ) : ℝ :=
  let x := legs t.n r
  let u := t.left s
  let v := t.right s
  if t.idx s = 0 then x v.w else
    interpolate (x u.w) (x v.w) (score s u) (score s v) t.goal

theorem mean_exponent (ht : t ∈ accepted) (s : Shift) :
    (exponent t s (first t.n) + exponent t s (first t.n+1)) / 2 =
      model t.n (t.width s) := by
  obtain ⟨hn,h₀,h₁,h₂⟩ := widths t ht
  have hf : Fits t s := by cases s; exact h₀; exact h₁; exact h₂
  have hv := pair hn hf.2
  by_cases hi : t.idx s = 0
  · simpa only [exponent,Trial.width,if_pos hi] using hv
  have hu := pair hn hf.1
  let u := t.left s
  let v := t.right s
  calc
    _ = interpolate (model t.n u.w) (model t.n v.w) (score s u) (score s v) t.goal := by
      unfold u v
      rw [← hu, ← hv]
      simp only [exponent, Trial.width, if_neg hi, interpolate]
      ring
    _ = _ := by
      simp only [Trial.width,if_neg hi,model,interpolate,u,v]
      split <;> ring

/-- The actual ordinate uses the geometric mean of the two model costs.
Averaging those costs directly is strictly more expensive exactly when
the two exponents are different. -/
theorem plotted (ht : t ∈ accepted) (s : Shift) :
    let x := exponent t s (first t.n)
    let y := exponent t s (first t.n+1)
    let G := work t.n (t.width s)
    let A := (dense t.n x + dense t.n y) / 2
    G = Real.sqrt (dense t.n x * dense t.n y) ∧ G ≤ A ∧ (G < A ↔ x ≠ y) := by
  have hn := (widths t ht).1
  have h := geometric (show 0 < t.n by omega)
    (exponent t s (first t.n)) (exponent t s (first t.n+1))
  rw [mean_exponent ht] at h
  exact h

end
end Paper.ReleaseRectangular
