import Paper.ReviewIterateWindowsData

/-!
# Figure 4a. Correctness and ordering of all interpolation intervals

For each plotted point and each of the three mean shifts, the returned
window is either the minimum measured window or solves the requested
equation in the first bracketing log-linear segment. We show that the
resulting cost intervals cannot reverse, even when a shift changes the
bracketing segment.
-/

set_option autoImplicit false

namespace Paper.ReviewIterate.Windows
open Real Paper.Empirical.Fit
noncomputable section

def score (s : Shift) (e : Entry) : ℝ := (value s e : ℝ) / 10^22

def Trial.goal (t : Trial) : ℝ := (t.target:ℝ) / 10^22

theorem goal_percent (t : Trial) : t.goal = (t.percent:ℝ) / 100 := by
  rw [Trial.goal,Trial.target]
  push_cast
  ring

def Trial.width (t : Trial) (s : Shift) : ℝ :=
  if t.idx s = 0 then (t.right s).w else
    interpolate (t.left s).w (t.right s).w (score s (t.left s)) (score s (t.right s)) t.goal

def Trial.line (t : Trial) (s : Shift) (x : ℝ) : ℝ :=
  let a := t.left s
  let b := t.right s
  exp (log (score s a) + (log (score s b) - log (score s a)) *
    ((x - a.w) / ((b.w:ℝ) - a.w)))

variable {t : Trial} {s u : Shift}

private theorem segment (h : Bracket t s) (hn : t.idx s ≠ 0) :
    0 < score s (t.right s) ∧ score s (t.right s) ≤ t.goal ∧
    t.goal < score s (t.left s) ∧ ((t.left s).w:ℝ) < (t.right s).w := by
  obtain ⟨_,_,hp,hl,hu⟩ := h
  obtain ⟨hw,hu⟩ := hu.resolve_left hn
  refine ⟨div_pos (by exact_mod_cast hp) (by norm_num),
    div_le_div_of_nonneg_right (by exact_mod_cast hl) (by norm_num),
    div_lt_div_of_pos_right (by exact_mod_cast hu) (by norm_num),
    by exact_mod_cast hw⟩

theorem specification (h : Bracket t s) :
    t.width s ∈ Set.Icc ((t.left s).w:ℝ) ((t.right s).w:ℝ) ∧
    (t.idx s = 0 ∨ t.line s (t.width s) = t.goal) := by
  by_cases hn : t.idx s = 0
  · simp [Trial.width,Trial.left,Trial.right,hn]
  obtain ⟨hp,hl,hu,hw⟩ := segment h hn
  have he := interpolate_spec hw (hl.trans_lt hu) hp hl hu.le
  rw [Trial.width,if_neg hn]
  exact ⟨he.1,Or.inr he.2⟩

private theorem fraction_mono {a b c d z : ℝ}
    (hb : 0 < b) (hbz : b ≤ z) (hza : z < a) (hdz : d ≤ z)
    (hac : a ≤ c) (hbd : b ≤ d) : fraction a b z ≤ fraction c d z := by
  have hz := hb.trans_le hbz
  have hd := hb.trans_le hbd
  have ha := hz.trans hza
  have hc := hza.trans_le hac
  rw [fraction,fraction,div_le_div_iff₀
    (sub_pos.mpr (log_lt_log hb (hbz.trans_lt hza)))
    (sub_pos.mpr (log_lt_log hd (hdz.trans_lt hc)))]
  have h₁ := mul_nonneg (sub_nonneg.mpr (log_le_log ha hac))
    (sub_nonneg.mpr (log_le_log hb hbz))
  have h₂ := mul_nonneg (sub_nonneg.mpr (log_le_log hz hza.le))
    (sub_nonneg.mpr (log_le_log hb hbd))
  linarith only [h₁,h₂]

theorem width_mono (hs : Bracket t s) (hu : Bracket t u) (ho : Ordered t s u)
    (hv : ∀ e, value s e ≤ value u e) : t.width s ≤ t.width u := by
  rcases ho with he | he
  · have hr : t.right u = t.right s := by rw [Trial.right,Trial.right,he]
    have hl : t.left u = t.left s := by rw [Trial.left,Trial.left,he]
    by_cases h : t.idx s = 0
    · simp [Trial.width,← he,h,hr]
    have h' : t.idx u ≠ 0 := by rwa [← he]
    obtain ⟨hp,hb,ha,hw⟩ := segment hs h
    have hd := (segment hu h').2.1
    rw [hr] at hd
    have hv' (e : Entry) : score s e ≤ score u e :=
      div_le_div_of_nonneg_right (by exact_mod_cast hv e) (by norm_num)
    rw [Trial.width,Trial.width,if_neg h,if_neg h',hr,hl,interpolate,interpolate]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (fraction_mono hp hb ha hd (hv' _) (hv' _)) (sub_nonneg.mpr hw.le))
  · exact (specification hs).1.2.trans (le_trans (by exact_mod_cast he)
      (specification hu).1.1)

/-- Parity-averaged work proxy at the interpolated width. -/
def work (n : ℕ) (x : ℝ) :=
  16 * (n:ℝ) * (2:ℝ) ^ (if n = 192 then 20 + 8*x else 16 + 4*x)

theorem work_mono (n : ℕ) : Monotone (work n) := by
  intro a b hab
  unfold work
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (by positivity)
  split <;> linarith

theorem bars (ht : t ∈ accepted) :
    t.width .minus ≤ t.width .center ∧ t.width .center ≤ t.width .plus ∧
    work t.n (t.width .minus) ≤ work t.n (t.width .center) ∧
    work t.n (t.width .center) ≤ work t.n (t.width .plus) := by
  obtain ⟨_,hm,hc,hp,h₁,h₂⟩ := checked t ht
  have hl := width_mono hm hc h₁ fun _ => Nat.sub_le _ _
  have hu := width_mono hc hp h₂ fun _ => Nat.le_add_right _ _
  exact ⟨hl,hu,work_mono t.n hl,work_mono t.n hu⟩

theorem all_bracketed (ht : t ∈ accepted) (s : Shift) :
    t.width s ∈ Set.Icc ((t.left s).w:ℝ) ((t.right s).w:ℝ) ∧
    (t.idx s = 0 ∨ t.line s (t.width s) = t.goal) := by
  obtain ⟨_,hm,hc,hp,_,_⟩ := checked t ht
  cases s
  · exact specification hm
  · exact specification hc
  · exact specification hp

end
end Paper.ReviewIterate.Windows
