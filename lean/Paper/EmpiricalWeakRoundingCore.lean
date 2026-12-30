import Paper.EmpiricalWeakRoundingData
import Paper.EmpiricalFit
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Field

/-!
# SM S9. Arithmetic certificates for weak-readout intervals

The two endpoint sums test a strict half-unit margin at the third
decimal place. Pointwise comparisons use directed endpoints throughout.
The proof allows every simultaneous choice of means in the intervals
and requires no independence assumption across cycle counts.
-/

set_option autoImplicit false
namespace Paper.Empirical.WeakRounding

open Finset Paper.Empirical.Fit
noncomputable section

variable {n : ℕ} {lo hi ol oh : Fin n → ℕ} {x y : Fin n → ℝ} {t : ℕ}

/-- Bounds on the mean products at the displayed cycle counts. -/
def Within (l u : Fin n → ℕ) (v : Fin n → ℝ) :=
  ∀ i, v i ∈ Set.Icc ((l i : ℝ) / scale) ((u i : ℝ) / scale)

/-- The exact mean of a directed endpoint vector. -/
def endpoint (l : Fin n → ℕ) : ℝ :=
  (↑(∑ i, l i) : ℝ) / ((scale:ℝ) * n)

/-- Check that both real boxes are nonempty, the no-readout scores
exceed the weak scores by less than 0.0038, and the weak mean rounds
strictly to t thousandths. All comparisons here are over naturals. -/
abbrev Cert (l u a b : Fin n → ℕ) (t : ℕ) :=
  0 < n ∧
  (∀ i, l i ≤ u i ∧ u i < a i ∧ a i ≤ b i ∧ b i < l i + 3800000000) ∧
  2 * t * (scale * n) < 2000 * (∑ i, l i) + scale * n ∧
  2000 * (∑ i, u i) < (2 * t + 1) * (scale * n)

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

theorem feasible (h : Cert lo hi ol oh t) :
    ∃ x y, Within lo hi x ∧ Within ol oh y := by
  have hle (a b : ℕ) (hab : a ≤ b) : (a:ℝ) / scale ≤ (b:ℝ) / scale :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) scale_pos.le
  exact ⟨fun i => (lo i : ℝ) / scale, fun i => (ol i : ℝ) / scale,
    fun i => ⟨le_rfl,hle _ _ (h.2.1 i).1⟩,
    fun i => ⟨le_rfl,hle _ _ (h.2.1 i).2.2.1⟩⟩

theorem average_bounds (hx : Within lo hi x) :
    avg x ∈ Set.Icc (endpoint lo) (endpoint hi) := by
  have endpoint_eq (l : Fin n → ℕ) :
      endpoint l = (∑ i, (l i : ℝ) / scale) / n := by
    rw [← sum_div,div_div,endpoint,Nat.cast_sum]
  rw [endpoint_eq,endpoint_eq,avg,Fintype.card_fin]
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun i _ => (hx i).1) (by positivity),
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => (hx i).2) (by positivity)⟩

theorem directed_gap (h : Cert lo hi ol oh t) (hx : Within lo hi x)
    (hy : Within ol oh y) (i : Fin n) :
    0 < y i - x i ∧ y i - x i < 0.0038 := by
  obtain ⟨_,h₁,_,h₂⟩ := h.2.1 i
  have h₃ : (oh i : ℝ) / scale < (lo i : ℝ) / scale + 0.0038 := by
    have hh : (oh i : ℝ) < (lo i : ℝ) + 3800000000 := by exact_mod_cast h₂
    norm_num [scale]
    linarith only [hh]
  exact ⟨sub_pos.mpr ((hx i).2.trans_lt
    ((div_lt_div_of_pos_right (Nat.cast_lt.mpr h₁) scale_pos).trans_le (hy i).1)),
    by linarith only [h₃,(hx i).1,(hy i).2]⟩

theorem cycle_gap (h : Cert lo hi ol oh t) (hx : Within lo hi x)
    (hy : Within ol oh y) (i : Fin n) : |x i - y i| < 0.008 := by
  obtain ⟨hl,hu⟩ := directed_gap h hx hy i
  rw [abs_sub_comm,abs_of_pos hl]
  exact hu.trans (by norm_num)

theorem half_unit (h : Cert lo hi ol oh t) (hx : Within lo hi x) :
    |avg x - (t:ℝ) / 1000| < 0.0005 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.1
  have hd : 0 < (scale:ℝ) * n := mul_pos scale_pos hn
  have hl : (t:ℝ) / 1000 - 0.0005 < endpoint lo := by
    have h₁ : 2 * (t:ℝ) * (scale * (n:ℝ)) <
        2000 * (↑(∑ i, lo i):ℝ) + scale * (n:ℝ) := by exact_mod_cast h.2.2.1
    apply (lt_div_iff₀ hd).mpr
    linarith only [h₁]
  have hu : endpoint hi < (t:ℝ) / 1000 + 0.0005 := by
    have h₂ : 2000 * (↑(∑ i, hi i):ℝ) <
        (2 * (t:ℝ) + 1) * (scale * (n:ℝ)) := by exact_mod_cast h.2.2.2
    apply (div_lt_iff₀ hd).mpr
    linarith only [h₂]
  obtain ⟨hl',hu'⟩ := average_bounds hx
  exact abs_lt.mpr ⟨by linarith only [hl,hl'],by linarith only [hu,hu']⟩

theorem nearest (h : Cert lo hi ol oh t) (hx : Within lo hi x) :
    round (1000 * avg x) = (t : ℤ) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (half_unit h hx)
  rw [round_eq,Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

end
end Paper.Empirical.WeakRounding
