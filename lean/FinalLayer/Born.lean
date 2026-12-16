import FinalLayer.Rotations
import FinalLayer.Deletion

/-! A signed Pauli expansion has one affine factor per measured site.
Its coefficients may depend on the gate realization and exterior record. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {α J : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
variable {A : AxisLaw μ} [Fintype J]

def response (A : AxisLaw μ) (c : J → ℝ) (a : J → Fin m → ℝ)
    (b : J → Fin m → Fin 3 → ℝ) (x : Cube m α) :=
  ∑ j, c j * ∏ i, (a j i + dot3 (b j i) (A.dir (x i)))

theorem response_affine (hd : Measurable A.dir) (c : J → ℝ)
    (a : J → Fin m → ℝ) (b : J → Fin m → Fin 3 → ℝ) :
    AffineAxes A (response A c a b) := by
  constructor
  · refine Finset.measurable_sum _ (fun j _ => Measurable.const_mul ?_ _)
    refine Finset.measurable_prod _ (fun i _ => measurable_const.add ?_)
    exact (dot_meas hd (b j i)).comp (measurable_pi_apply i)
  · refine ⟨∑ j, |c j| * ∏ i, (|a j i| + radius (b j i)), ?_⟩
    intro x
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul, Finset.abs_prod]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ =>
      (abs_add_le _ _).trans (add_le_add le_rfl (A.support (b j i) (x i))))
  · intro i x
    let d := fun j => c j * ∏ k ∈ univ.erase i, (a j k + dot3 (b j k) (A.dir (x k)))
    refine ⟨∑ j, d j * a j i, fun t => ∑ j, d j * b j i t, ?_⟩
    intro v
    have he : ∀ j, c j * ∏ k, (a j k + dot3 (b j k) (A.dir (Function.update x i v k))) =
        d j * (a j i + dot3 (b j i) (A.dir v)) := by
      intro j
      rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self, ← mul_assoc]
      unfold d
      congr 2
      apply prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (mem_erase.mp hk).1]
    unfold response
    simp_rw [he,mul_add]
    rw [sum_add_distrib]
    congr 1
    unfold dot3
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro j _
    ring

def bornTable (A : AxisLaw μ) (c : J → ℝ) (a : J → Fin m → ℝ)
    (b : J → Fin m → Fin 3 → ℝ) (x : Cube m α) (s : Bits m) :=
  (∑ j, c j * ∏ i, (a j i + (if s i then -1 else 1) *
    dot3 (b j i) (A.dir (x i)))) / 2^m

theorem born_score (A : AxisLaw μ) (c : J → ℝ) (a : J → Fin m → ℝ)
    (b : J → Fin m → Fin 3 → ℝ) (x : Cube m α) :
    bornTable A c a b x = score A (response A c a b) x := by
  funext s
  unfold bornTable score response
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  apply prod_congr rfl
  intro i _
  cases h : s i <;> simp [orient,h,A.antipodal]

variable {G I Z : Type*} [MeasurableSpace G] [Mul G] [MeasurableMul₂ G]
variable [Fintype I] [Fintype Z] [IsProbabilityMeasure μ]

/-- S47 specialized to a product of left-invariant gate distributions.
The input equation is an identity of tables before taking absolute values. -/
theorem gate_deletion (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    {V : Cube m α → I → G} (hV : Measurable V) (hd : Measurable A.dir)
    {T : (I → G) → Z → Bits m → ℝ}
    (ht : ∀ z s, Statistic (fun u => T u z s))
    (c : (I → G) → Z → J → ℝ) (a : (I → G) → Z → J → Fin m → ℝ)
    (b : (I → G) → Z → J → Fin m → Fin 3 → ℝ)
    (hb : ∀ x u z, T (leftAction V x u) z = bornTable A (c u z) (a u z) (b u z) x)
    (hm : 0 < m) {r η : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hη : 0 ≤ η) (hu : η ≤ lossRate m r) :
    let P := Measure.pi (fun _ : I => ν)
    (∑ i, ∫ u, ∑ z, eraseOne (T u z) i ∂P)/(m:ℝ) ≤
      (1-η)*(∫ u, ∑ z, tableNorm (T u z) ∂P) +
      η/r * (∫ u, ∑ z, eraseAll (T u z) ∂P) := by
  exact deletion (product_left_meas hV) (product_left ν V) ht
    (fun u z => response_affine hd (c u z) (a u z) (b u z))
    (fun x u z => (hb x u z).trans (born_score _ _ _ _ _)) hm hr hr' hη hu

end
end FinalLayer
