import Paper.ReleaseRectangularCost

/-!
# SM S11, which inferred widths satisfy the stated bulk condition?

For each plotted point, compare the interpolated width plus twice the
depth with the physical number of rows. The four exceptions persist
throughout the interval between the two reported error-bar endpoints.
The sharper row-pair identity in ReleaseRectangularCost applies there too.
-/

set_option autoImplicit false
namespace Paper.ReleaseRectangular
open Real Paper.Empirical.Fit Paper.ReviewIterate.Windows Paper.RouteStatistics
noncomputable section

/-- Entries are (qubits, omissions, target in percent). -/
def wide : List Trial := [⟨192,1,3⟩,⟨192,2,3⟩,⟨192,2,2⟩,⟨192,4,2⟩]

theorem wide_count :
    accepted.length = 26 ∧ wide.length = 4 ∧ wide.Nodup ∧ ∀ t ∈ wide, t ∈ accepted := by
  exact ⟨coverage.1, rfl, by decide, by decide +kernel⟩

variable {t : Trial} {s : Shift}

private theorem strict_width (h : Bracket t s) (hi : t.idx s ≠ 0)
    (hy : value s (t.right s) < t.target) :
    ((t.left s).w : ℝ) < t.width s ∧ t.width s < ((t.right s).w : ℝ) := by
  obtain ⟨_,_,hp,_,hr⟩ := h
  obtain ⟨hw,hl⟩ := hr.resolve_left hi
  have hv : 0 < score s (t.right s) := div_pos (by exact_mod_cast hp) (by norm_num)
  have hb : score s (t.right s) < t.goal :=
    div_lt_div_of_pos_right (by exact_mod_cast hy) (by norm_num)
  have ha : t.goal < score s (t.left s) :=
    div_lt_div_of_pos_right (by exact_mod_cast hl) (by norm_num)
  have hm : ((t.left s).w : ℝ) < (t.right s).w := by exact_mod_cast hw
  have hd := sub_pos.mpr (log_lt_log hv (hb.trans ha))
  have hp' : 0 < fraction (score s (t.left s)) (score s (t.right s)) t.goal :=
    div_pos (sub_pos.mpr (log_lt_log (hv.trans hb) ha)) hd
  have hu : fraction (score s (t.left s)) (score s (t.right s)) t.goal < 1 :=
    (div_lt_one hd).mpr (sub_lt_sub_left (log_lt_log hv hb) _)
  rw [Trial.width,if_neg hi,interpolate]
  exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hm) hp'),
    by linarith only [mul_lt_of_lt_one_right (sub_pos.mpr hm) hu]⟩

/-- Exact integer comparisons suffice on the archived grid. At an endpoint
equal to the cutoff, strictness of log interpolation decides the side. -/
private theorem bounds : ∀ t ∈ accepted,
    if t ∈ wide then
      t.idx .minus ≠ 0 ∧ value .minus (t.right .minus) < t.target ∧
      height t.n ≤ (t.left .minus).w + 2*depth t.n
    else
      (t.right .plus).w + 2*depth t.n < height t.n ∨
      (t.idx .plus ≠ 0 ∧ value .plus (t.right .plus) < t.target ∧
        (t.right .plus).w + 2*depth t.n ≤ height t.n) := by
  decide +kernel

theorem domain (ht : t ∈ accepted) {x : ℝ}
    (hx : x ∈ Set.Icc (t.width .minus) (t.width .plus)) :
    if t ∈ wide then (height t.n : ℝ) < x + 2 * depth t.n
    else x + 2 * depth t.n < (height t.n : ℝ) := by
  have h := bounds t ht
  obtain ⟨_,hm,_,hp,_,_⟩ := checked t ht
  split
  · rename_i hw
    rw [if_pos hw] at h
    obtain ⟨hi,hy,hh⟩ := h
    have hle : (height t.n : ℝ) ≤ (t.left .minus).w + 2 * (depth t.n : ℝ) := by
      exact_mod_cast hh
    exact hle.trans_lt (add_lt_add_right ((strict_width hm hi hy).1.trans_le hx.1) _)
  · rename_i hw
    rw [if_neg hw] at h
    rcases h with h | ⟨hi,hy,hh⟩
    · have hlt : ((t.right .plus).w:ℝ) + 2 * (depth t.n:ℝ) < height t.n := by
        exact_mod_cast h
      exact lt_of_le_of_lt (add_le_add_right (hx.2.trans (specification hp).1.2) _) hlt
    · have hle : ((t.right .plus).w:ℝ) + 2 * (depth t.n:ℝ) ≤ height t.n := by
        exact_mod_cast hh
      exact lt_of_lt_of_le (add_lt_add_right (hx.2.trans_lt (strict_width hp hi hy).2) _) hle

/-- Use the unrounded first crossing for any pointwise perturbation within
the stated one-standard-error bands, including the center curve. -/
theorem domain_iff (ht : t ∈ accepted) {y : Entry → ℝ} (hy : Within t y) :
    ∃ x, IsLeast (feasible t y) x ∧
      ((height t.n : ℝ) < x + 2 * depth t.n ↔ t ∈ wide) ∧
      (x + 2 * depth t.n < (height t.n : ℝ) ↔ t ∉ wide) := by
  obtain ⟨x,hx,hi,_⟩ := envelope ht hy
  refine ⟨x,hx,?_⟩
  have h := domain ht hi
  split at h
  · rename_i hw
    simp only [h,not_lt.mpr h.le,hw,not_true_eq_false,iff_self,and_self]
  · rename_i hw
    simp only [h,not_lt.mpr h.le,hw,not_false_eq_true,iff_self,and_self]

end
end Paper.ReleaseRectangular
