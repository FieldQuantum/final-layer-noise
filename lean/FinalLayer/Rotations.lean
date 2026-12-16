import FinalLayer.Axes
import Mathlib.MeasureTheory.Group.Measure

/-! From a uniform one-dimensional projection to the cap bound, and from
independent left-invariant gate laws to a rotation of an entire circuit. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Uniform projection onto a diameter, specified by interval probabilities. -/
def UniformProjection (μ : Measure α) (d : α → Fin 3 → ℝ) : Prop :=
  ∀ (b : Fin 3 → ℝ), 0 < radius b → ∀ l u : ℝ, l ≤ u →
    μ.real {x | l < dot3 b (d x) ∧ dot3 b (d x) < u} =
      max 0 (min u (radius b) - max l (-radius b))/(2*radius b)

theorem dot_meas {d : α → Fin 3 → ℝ} (hd : Measurable d) (b : Fin 3 → ℝ) :
    Measurable (fun x => dot3 b (d x)) :=
  Finset.measurable_sum _ (fun i _ =>
    (((measurable_pi_apply i).comp hd).const_mul (b i)))

theorem cap_of_projection {d : α → Fin 3 → ℝ} (hd : Measurable d)
    (P : UniformProjection μ d) (b : Fin 3 → ℝ) (a t : ℝ) (ht : 0 ≤ t) :
    radius b * (∫ v, small t (a + dot3 b (d v)) ∂μ) ≤ t := by
  rcases (show 0 ≤ radius b from Real.sqrt_nonneg _).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]; exact ht
  let S := {x | -t-a < dot3 b (d x) ∧ dot3 b (d x) < t-a}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const (dot_meas hd b)).inter
    (measurableSet_lt (dot_meas hd b) measurable_const)
  have he : (fun v => small t (a + dot3 b (d v))) = S.indicator (1 : α → ℝ) := by
    funext v
    have hh : |a + dot3 b (d v)| < t ↔ v ∈ S := by
      rw [abs_lt]
      change _ ↔ -t-a < dot3 b (d v) ∧ dot3 b (d v) < t-a
      constructor <;> intro h <;> constructor <;> linarith
    simp only [small, hh, Set.indicator, Pi.one_apply]
  rw [he,integral_indicator_one hS]
  unfold S
  rw [P b hp _ _ (by linarith), ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hmax : max 0 (min (t-a) (radius b) - max (-t-a) (-radius b)) ≤ 2*t :=
    max_le (by positivity) (by
      have hs := min_le_left (t-a) (radius b)
      have hl := le_max_left (-t-a) (-radius b)
      linarith)
  exact (mul_le_mul_of_nonneg_left hmax hp.le).trans (le_of_eq (by ring))

variable {G I : Type*} [MeasurableSpace G] [Mul G] [MeasurableMul₂ G] [Fintype I]

def leftAction (V : α → I → G) (x : α) (u : I → G) (i : I) := V x i * u i

omit [MeasurableSpace α] in
theorem product_left (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (V : α → I → G) (x : α) :
    MeasurePreserving (leftAction V x)
      (Measure.pi (fun _ : I => ν)) (Measure.pi (fun _ : I => ν)) := by
  exact measurePreserving_pi _ _ (fun i => measurePreserving_mul_left ν (V x i))

omit [Fintype I] in
theorem product_left_meas {V : α → I → G} (hV : Measurable V) :
    Measurable (fun p : (I → G) × α => leftAction V p.2 p.1) := by
  apply measurable_pi_lambda
  intro i
  exact ((measurable_pi_apply i).comp (hV.comp measurable_snd)).mul
    ((measurable_pi_apply i).comp measurable_fst)

end
end FinalLayer
