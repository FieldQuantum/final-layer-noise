import FinalLayer.Resampling
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! Independent coordinates, one-site refresh, and the two-endpoint coupling. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}

abbrev Cube (m : ℕ) (α : Type*) := Fin m → α

abbrev axes (μ : Measure α) (m : ℕ) := Measure.pi (fun _ : Fin m => μ)

theorem map_mean {μ : Measure α} {ν : Measure β} {f : α → β}
    (h : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hg.aestronglyMeasurable, h.map_eq]

theorem bounded_int {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (h : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

theorem meas_abs {f : α → ℝ} (h : Measurable f) : Measurable (fun x => |f x|) :=
  continuous_abs.measurable.comp h

theorem meas_small {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => small (f x) (g x)) :=
  Measurable.ite (measurableSet_lt (meas_abs hg) hf) measurable_const measurable_const

theorem meas_flag {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x => positiveFlag (f x)) :=
  Measurable.ite (measurableSet_le measurable_const hf) measurable_const measurable_const

theorem int_small {μ : Measure α} [IsFiniteMeasure μ] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun x => small (f x) (g x)) μ := by
  apply bounded_int (meas_small hf hg) (B := 1)
  intro x
  unfold small
  split <;> norm_num

def splice (k : ℕ) (x y : Cube m α) : Cube m α :=
  fun j => if j.val < k then y j else x j

def mixAxes (P : Fin m → Prop) [DecidablePred P] (p : Cube m α × Cube m α) :
    Cube m α := fun j => if P j then p.2 j else p.1 j

variable (μ : Measure α) [IsProbabilityMeasure μ]

theorem independent_mix (P : Fin m → Prop) [DecidablePred P] :
    MeasurePreserving (mixAxes P) ((axes μ m).prod (axes μ m)) (axes μ m) := by
  let f := fun (i : Fin m) (z : α × α) => if P i then z.2 else z.1
  have hi : ∀ i, MeasurePreserving (f i) (μ.prod μ) μ := by
    intro i
    by_cases h : P i
    · change MeasurePreserving (fun z : α × α => if P i then z.2 else z.1) _ _
      simp only [if_pos h]
      exact ⟨measurable_snd, by simp⟩
    · change MeasurePreserving (fun z : α × α => if P i then z.2 else z.1) _ _
      simp only [if_neg h]
      exact ⟨measurable_fst, by simp⟩
  have h := measurePreserving_arrowProdEquivProdArrow α α (Fin m)
    (fun _ => μ) (fun _ => μ)
  exact (measurePreserving_pi _ _ hi).comp (MeasurePreserving.symm _ h)

theorem splice_law (k : ℕ) :
    MeasurePreserving (fun p : Cube m α × Cube m α => splice k p.1 p.2)
      ((axes μ m).prod (axes μ m)) (axes μ m) :=
  independent_mix μ (fun j => j.val < k)

theorem eval_law (i : Fin m) :
    MeasurePreserving (fun x : Cube m α => x i) (axes μ m) μ := by
  refine ⟨measurable_pi_apply i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  change axes μ m (Function.eval i ⁻¹' s) = μ s
  rw [← Set.univ_pi_update_univ, Measure.pi_pi]
  rw [prod_eq_single i]
  · simp
  · intro j _ h
    simp [Function.update_of_ne h]
  · simp

theorem fixed_splice_meas (k : ℕ) (x : Cube m α) :
    Measurable (splice k x) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j.val < k
  · simpa [splice, h] using (measurable_pi_apply j : Measurable (fun y : Cube m α => y j))
  · simp [splice, h, measurable_const]

theorem update_meas (i : Fin m) (x : Cube m α) :
    Measurable (Function.update x i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · subst j
    simpa using (measurable_id : Measurable (fun y : α => y))
  · simp [Function.update_of_ne h, measurable_const]

theorem refresh_law (i : Fin m) :
    MeasurePreserving (fun p : Cube m α × Cube m α => Function.update p.1 i (p.2 i))
      ((axes μ m).prod (axes μ m)) (axes μ m) := by
  have he : (fun p : Cube m α × Cube m α => Function.update p.1 i (p.2 i)) =
      mixAxes (fun j => j = i) := by
    funext p j
    by_cases h : j = i
    · subst j; simp [mixAxes]
    · simp [mixAxes, h]
  rw [he]
  exact independent_mix μ _

/-- Fubini: resample coordinate i, retaining all the others. -/
theorem integrate_refresh {f : Cube m α → ℝ} (i : Fin m)
    (hf : Measurable f) (hi : Integrable f (axes μ m)) :
    (∫ x, f x ∂axes μ m) =
      ∫ x, ∫ v, f (Function.update x i v) ∂μ ∂axes μ m := by
  have hm := refresh_law μ i
  have hh := (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  simp only [Function.comp_def] at hh
  rw [← map_mean hm hf, integral_prod _ hh]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  exact map_mean (eval_law μ i) (hf.comp (update_meas i x))

omit [MeasurableSpace α] in
theorem splice_update (i : Fin m) (x y : Cube m α) (v : α) :
    splice i.val x (Function.update y i v) = splice i.val x y ∧
    splice (i.val+1) x (Function.update y i v) =
      Function.update (splice i.val x y) i v := by
  constructor <;> funext j <;> by_cases h : j = i
  · subst j; simp [splice]
  · simp [splice, h]
  · subst j; simp [splice]
  · have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
    have he : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [splice, h, he]

omit [MeasurableSpace α] in
theorem splice_zero (x y : Cube m α) : splice 0 x y = x := by
  funext j; simp [splice]

omit [MeasurableSpace α] in
theorem splice_end (x y : Cube m α) : splice m x y = y := by
  funext j; simp [splice, j.isLt]

end
end FinalLayer
