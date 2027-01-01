import Paper.ReviewIterateWindows
import Mathlib.Topology.Order.Compact

/-!
# Figure 4a. The first width on the entire measured log-linear curve

The criterion is the first width at which the interpolated log error is
at most the log target, with saturation at the smallest measured width.
The domain contains only measured knots and the intervals joining
consecutive knots. Endpoints of the archived bars will also bound the
first width of every pointwise perturbation within one standard error.
-/

set_option autoImplicit false
namespace Paper.RouteStatistics
open Real Paper.ReviewIterate.Windows
noncomputable section

variable {t : Trial} {s : Shift} {a b : Entry} {x : ℝ}

def Adjacent (t : Trial) (a b : Entry) : Prop :=
  a.w ≤ b.w ∧ ∀ e ∈ t.rows, e.w ≤ a.w ∨ b.w ≤ e.w

def portion (a b : Entry) (x : ℝ) : ℝ := (x - a.w) / ((b.w : ℝ) - a.w)

def line (y : Entry → ℝ) (a b : Entry) (x : ℝ) : ℝ :=
  log (y a) + (log (y b) - log (y a)) * portion a b x

/-- Widths meeting the target on an adjacent measured segment. A single
knot can be represented by a degenerate segment, whose portion is zero. -/
def feasible (t : Trial) (y : Entry → ℝ) : Set ℝ :=
  {x | ∃ a ∈ t.rows, ∃ b ∈ t.rows, Adjacent t a b ∧
    x ∈ Set.Icc (a.w : ℝ) (b.w : ℝ) ∧ line y a b x ≤ log t.goal}

private theorem compact_feasible (t : Trial) (y : Entry → ℝ) :
    IsCompact (feasible t y) := by
  classical
  let segment := fun (a b : Entry) =>
    Set.Icc (a.w : ℝ) (b.w : ℝ) ∩ {x | line y a b x ≤ log t.goal}
  have he : feasible t y =
      ⋃ a ∈ {e | e ∈ t.rows}, ⋃ b ∈ {e | e ∈ t.rows},
        if Adjacent t a b then segment a b else ∅ := by
    ext x
    simp only [feasible, Set.mem_setOf_eq, Set.mem_iUnion, segment]
    simp only [Set.mem_ite_empty_right, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor <;> rintro ⟨a, ha, b, hb, h⟩ <;> exact ⟨a, ha, b, hb, h⟩
  rw [he]
  apply t.rows.finite_toSet.isCompact_biUnion
  intro a _
  apply t.rows.finite_toSet.isCompact_biUnion
  intro b _
  split
  · exact isCompact_Icc.inter_right
      (isClosed_le (by unfold line portion; fun_prop) continuous_const)
  · exact isCompact_empty

private theorem portion_range (hx : x ∈ Set.Icc (a.w : ℝ) (b.w : ℝ)) :
    portion a b x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := hx
  unfold portion
  refine ⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (hl.trans hu)), ?_⟩
  rcases lt_or_eq_of_le (hl.trans hu) with h | h
  · exact (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hu _)
  · rw [h, sub_self, div_zero]
    exact zero_le_one

private theorem line_gt {y : Entry → ℝ} {z : ℝ}
    (hx : x ∈ Set.Icc (a.w : ℝ) (b.w : ℝ))
    (ha : z < log (y a)) (hb : z < log (y b)) : z < line y a b x := by
  obtain ⟨hl, hu⟩ := portion_range hx
  unfold line
  rcases le_total (log (y a)) (log (y b)) with h | h
  · exact ha.trans_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) hl))
  · have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)
    linarith only [hb, hh]

theorem feasible_anti {y z : Entry → ℝ}
    (h : ∀ e ∈ t.rows, 0 < y e ∧ y e ≤ z e) :
    feasible t z ⊆ feasible t y := by
  rintro x ⟨a, ha, b, hb, hab, hx, hz⟩
  refine ⟨a, ha, b, hb, hab, hx, le_trans ?_ hz⟩
  obtain ⟨hl, hu⟩ := portion_range hx
  have h₁ := mul_le_mul_of_nonneg_right
    (log_le_log (h a ha).1 (h a ha).2) (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_right (log_le_log (h b hb).1 (h b hb).2) hl
  unfold line
  linarith only [h₁, h₂]

theorem first_between {y z v : Entry → ℝ} {l u : ℝ}
    (hl : IsLeast (feasible t y) l) (hu : IsLeast (feasible t z) u)
    (h : ∀ e ∈ t.rows, 0 < y e ∧ y e ≤ v e ∧ v e ≤ z e) :
    ∃ x, IsLeast (feasible t v) x ∧ x ∈ Set.Icc l u ∧
      work t.n x ∈ Set.Icc (work t.n l) (work t.n u) := by
  have h₁ := feasible_anti (t := t) (y := y) (z := v)
    fun e he => ⟨(h e he).1, (h e he).2.1⟩
  have h₂ := feasible_anti (t := t) (y := v) (z := z)
    fun e he => ⟨(h e he).1.trans_le (h e he).2.1, (h e he).2.2⟩
  obtain ⟨w, hw⟩ := (compact_feasible t v).exists_isLeast ⟨_, h₂ hu.1⟩
  have hlow := hl.2 (h₁ hw.1)
  have hhigh := hw.2 (h₂ hu.1)
  exact ⟨w, hw, ⟨hlow, hhigh⟩, work_mono _ hlow, work_mono _ hhigh⟩

theorem empty_of_above {y : Entry → ℝ} (hz : 0 < t.goal)
    (h : ∀ e ∈ t.rows, t.goal < y e) : feasible t y = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  rintro x ⟨a, ha, b, hb, _, hx, hh⟩
  exact not_le_of_gt (line_gt hx (log_lt_log hz (h a ha)) (log_lt_log hz (h b hb))) hh

/-- The grid check uses natural widths only. It ensures that every
earlier knot is above target and that equal widths have equal values. -/
abbrev Grid (t : Trial) (s : Shift) :=
  (t.left s).w ≤ (t.right s).w ∧
  ∀ e ∈ t.rows,
    (e.w ≤ (t.left s).w ∨ (t.right s).w ≤ e.w) ∧
    (e.w < (t.right s).w → t.idx s ≠ 0 ∧ t.target < value s e) ∧
    (e.w = (t.left s).w → value s e = value s (t.left s)) ∧
    (e.w = (t.right s).w → value s e = value s (t.right s))

private theorem index_mem {i : ℕ} (h : i < t.rows.length) : t.atIndex i ∈ t.rows := by
  rw [Trial.atIndex, List.getElem?_eq_getElem h]
  exact List.getElem_mem _

private theorem score_gt {e : Entry} (h : t.target < value s e) :
    t.goal < score s e :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

private theorem bracket_goal (h : Bracket t s) :
    0 < score s (t.right s) ∧ score s (t.right s) ≤ t.goal :=
  ⟨div_pos (by exact_mod_cast h.2.2.1) (by norm_num),
    div_le_div_of_nonneg_right (by exact_mod_cast h.2.2.2.1) (by norm_num)⟩

private theorem left_mem (h : Bracket t s) : t.left s ∈ t.rows :=
  index_mem (lt_of_le_of_lt (Nat.sub_le _ _) h.1)

private theorem at_width (h : Bracket t s) (hg : Grid t s) :
    t.width s ∈ feasible t (score s) := by
  obtain ⟨hx, he⟩ := specification h
  refine ⟨t.left s, left_mem h, t.right s, index_mem h.1,
    ⟨hg.1, fun e he => (hg.2 e he).1⟩, hx, ?_⟩
  rcases he with hidx | he
  · have hsame : t.left s = t.right s := by simp [Trial.left,Trial.right,hidx]
    simp only [line, hsame, sub_self, zero_mul, add_zero]
    exact log_le_log (bracket_goal h).1 (bracket_goal h).2
  · change exp (line (score s) (t.left s) (t.right s) (t.width s)) = t.goal at he
    exact le_of_eq (by rw [← he, log_exp])

private theorem preceding (h : Bracket t s) (hn : t.idx s ≠ 0)
    (hx : x < t.width s) :
    log t.goal < line (score s) (t.left s) (t.right s) x := by
  obtain ⟨hw, ha⟩ := h.2.2.2.2.resolve_left hn
  obtain ⟨hp, hb⟩ := bracket_goal h
  have hd := log_lt_log hp (hb.trans_lt (score_gt ha))
  have him := div_lt_div_of_pos_right (sub_lt_sub_right hx ((t.left s).w : ℝ))
    (sub_pos.mpr (show ((t.left s).w : ℝ) < (t.right s).w by exact_mod_cast hw))
  have he := (specification h).2.resolve_left hn
  change exp (line (score s) (t.left s) (t.right s) (t.width s)) = t.goal at he
  rw [← he, log_exp, line, line]
  exact add_lt_add_left (mul_lt_mul_of_neg_left him (sub_neg.mpr hd)) _

/-- Log-linear interpolation on the selected segment gives the first
feasible width anywhere in the measured domain, including saturation. -/
theorem first_width (h : Bracket t s) (hg : Grid t s) :
    IsLeast (feasible t (score s)) (t.width s) := by
  refine ⟨at_width h hg, ?_⟩
  rintro x ⟨a, ha, b, hb, hab, hx, hh⟩
  by_contra! hxw
  have hxr := hxw.trans_le (specification h).1.2
  have har : a.w < (t.right s).w := by exact_mod_cast hx.1.trans_lt hxr
  obtain ⟨hn, hva⟩ := (hg.2 a ha).2.1 har
  have hlr := (h.2.2.2.2.resolve_left hn).1
  have hbr := (hab.2 (t.right s) (index_mem h.1)).resolve_left (not_le_of_gt har)
  rcases lt_or_eq_of_le hbr with hl | he
  · have hz := (bracket_goal h).1.trans_le (bracket_goal h).2
    exact not_le_of_gt (line_gt hx (log_lt_log hz (score_gt hva))
      (log_lt_log hz (score_gt ((hg.2 b hb).2.1 hl).2))) hh
  · have hal := le_antisymm ((hg.2 a ha).1.resolve_right (not_le_of_gt har))
      ((hab.2 (t.left s) (left_mem h)).resolve_right (by omega))
    have h₁ : score s a = score s (t.left s) := by
      rw [score, score, (hg.2 a ha).2.2.1 hal]
    have h₂ : score s b = score s (t.right s) := by
      rw [score, score, (hg.2 b hb).2.2.2 he]
    unfold line portion at hh
    rw [h₁, h₂, hal, he] at hh
    exact not_le_of_gt (preceding h hn hxw) hh

end
end Paper.RouteStatistics
