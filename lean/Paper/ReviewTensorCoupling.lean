import Paper.LabelWords
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-!
# Shared uniform draws for masks and categorical choices

A finite readout of a probability space has TV distance bounded by the
probability of differing on that same space. For independent site uniforms
we make the intermediate mismatch events explicit.
-/
set_option autoImplicit false
namespace Paper.ReviewTensor
noncomputable section
open Finset MeasureTheory FinalLayer

variable {Ω X : Type} [MeasurableSpace Ω]

def Fibers (f : Ω → X) : Prop := ∀ x, MeasurableSet {u | f u = x}

def law (μ : Measure Ω) (f : Ω → X) (x : X) := μ.real {u | f u = x}

section Coupling
variable [Fintype X] (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → X}

theorem law_sum (hf : Fibers f) : ∑ x, law μ f x = 1 := by
  have h : (⋃ x, {u | f u = x}) = Set.univ := by ext; simp
  unfold law
  rw [← measureReal_iUnion_fintype _ hf, h, measureReal_univ_eq_one]
  intro i j hij
  exact Set.disjoint_left.mpr fun u hi hj => hij ((show f u = i from hi).symm.trans hj)

/-- A common source of randomness is a coupling, even if some labels never occur. -/
theorem tv_coupled (hf : Fibers f) (hg : Fibers g) :
    tv (law μ f) (law μ g) ≤ μ.real {u | f u ≠ g u} := by
  let B := fun x => {u | f u = x} ∩ {u | g u = x}
  have hm (x) : MeasurableSet (B x) := (hf x).inter (hg x)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun u hi hj =>
      hij ((show f u = i from hi.1).symm.trans hj.1)
  have he : {u | f u ≠ g u} = (⋃ x, B x)ᶜ := by
    ext u
    simp [B, eq_comm]

  have hb (x) : |law μ f x - law μ g x| ≤ law μ f x + law μ g x - 2 * μ.real (B x) := by
    have hl : μ.real (B x) ≤ law μ f x := measureReal_mono Set.inter_subset_left
    have hr : μ.real (B x) ≤ law μ g x := measureReal_mono Set.inter_subset_right
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [he, measureReal_compl (MeasurableSet.iUnion hm), measureReal_univ_eq_one,
    measureReal_iUnion_fintype hd hm]
  unfold tv
  refine (div_le_div_of_nonneg_right (sum_le_sum fun x _ => hb x)
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, law_sum μ hf, law_sum μ hg]
  exact le_of_eq (by ring)

end Coupling

def unitDraw : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure unitDraw := by
  constructor
  simp [unitDraw, Measure.restrict_apply_univ, Real.volume_Ico]

theorem below {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    unitDraw.real {u | u < a} = a := by
  have he : {u | u < a} ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 a := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le ha.2⟩⟩
  rw [unitDraw, measureReal_restrict_apply' measurableSet_Ico, he,
    Real.volume_real_Ico_of_le ha.1, sub_zero]

/-- Two thresholds use the very same real uniform. -/
theorem threshold_mismatch {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    unitDraw.real {u | ¬(u < a ↔ u < b)} = |a-b| := by
  have aux {x y : ℝ} (h₁ : 0 ≤ x) (h₂ : y ≤ 1) (h : x ≤ y) :
      unitDraw.real {u | ¬(u < x ↔ u < y)} = y - x := by
    have he : {u | ¬(u < x ↔ u < y)} ∩ Set.Ico 0 1 = Set.Ico x y := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ico]
      constructor
      · exact fun p => ⟨le_of_not_gt (fun hx => p.1 (iff_of_true hx (hx.trans_le h))),
          Classical.byContradiction fun hy => p.1 (iff_of_false (fun hx => hy (hx.trans_le h)) hy)⟩
      · exact fun p => ⟨fun hn => not_lt_of_ge p.1 (hn.mpr p.2), h₁.trans p.1, p.2.trans_le h₂⟩
    rw [unitDraw, measureReal_restrict_apply' measurableSet_Ico, he, Real.volume_real_Ico_of_le h]
  rcases le_total a b with h | h
  · rw [aux ha.1 hb.2 h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · simp_rw [iff_comm (a := _ < a) (b := _ < b)]
    rw [aux hb.1 ha.2 h, abs_of_nonneg (sub_nonneg.mpr h)]

variable {V : Type} [Fintype V]

abbrev independent (V : Type) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi fun _ => unitDraw

theorem coordinate_law (i : V) (s : Set ℝ) :
    (independent V).real {u | u i ∈ s} = unitDraw.real s := by
  classical
  change (independent V).real (Function.eval i ⁻¹' s) = _
  rw [← Set.univ_pi_update_univ (α := fun _ : V => ℝ) i s, measureReal_def, independent, Measure.pi_pi,
    prod_eq_single i, Function.update_self]
  · rfl
  · intro j _ hj
    rw [Function.update_of_ne hj, measure_univ]
  · simp

/-- Both readouts at site i see the same input. No measurability
requirement is needed for the outer probability union bound. -/
theorem mismatch_union {Y : Type} (f g : V → ℝ → Y) :
    (independent V).real {u | (fun i => f i (u i)) ≠ fun i => g i (u i)} ≤
      ∑ i, unitDraw.real {u | f i u ≠ g i u} := by
  let E := fun i => {u : V → ℝ | f i (u i) ≠ g i (u i)}
  have he : {u : V → ℝ | (fun i => f i (u i)) ≠ fun i => g i (u i)} = ⋃ i, E i := by
    ext u
    simp only [Set.mem_iUnion, E, Set.mem_setOf_eq, ne_eq, funext_iff, not_forall]
  rw [he]
  refine (measureReal_iUnion_fintype_le E).trans_eq ?_
  exact sum_congr rfl fun i _ => coordinate_law i {a | f i a ≠ g i a}

end
end Paper.ReviewTensor
