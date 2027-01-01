import Paper.RouteSphereCartesian

/-!
# S4. Cartesian span and dimension on the product sphere

The products with factors 1, x, y or z are separately affine. Their
span contains every separately affine function by coefficient recovery.
Uniqueness of the expansion gives the exact dimension on the sphere.
-/
set_option autoImplicit false

namespace Paper.RouteSphere
open Finset FinalLayer Paper.ReviewMaskavg.Surface
noncomputable section

variable {m : ℕ} {f g : Cube m Sphere → ℝ}

theorem monomial_update (s : Word m) (i : Fin m) (x : Cube m Sphere) (u : Sphere) :
    monomial s (Function.update x i u) =
      factor (s i) u * ∏ j ∈ univ.erase i, factor (s j) (x j) := by
  unfold monomial
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem monomial_affine (s : Word m) : SeparatelyAffine (monomial s) := by
  intro i x
  let d := ∏ j ∈ univ.erase i, factor (s j) (x j)
  cases h : s i with
  | none =>
    refine ⟨d,0,fun u => ?_⟩
    simp [monomial_update,h,d,factor,dot3]
  | some k =>
    refine ⟨0,fun j => if j = k then d else 0,fun u => ?_⟩
    simp [monomial_update,h,d,factor,dot3,ite_mul,mul_comm]

theorem sum_affine (hf : SeparatelyAffine f) (hg : SeparatelyAffine g) :
    SeparatelyAffine (f + g) := by
  intro i x
  obtain ⟨a,b,hf'⟩ := hf i x
  obtain ⟨c,d,hg'⟩ := hg i x
  refine ⟨a+c,b+d,fun u => ?_⟩
  simp only [Pi.add_apply,hf',hg',dot3,add_mul,sum_add_distrib]
  ring

theorem scale_affine (hf : SeparatelyAffine f) (r : ℝ) :
    SeparatelyAffine (r • f) := by
  intro i x
  obtain ⟨a,b,h⟩ := hf i x
  refine ⟨r*a,r • b,fun u => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,h,dot3,mul_add,mul_sum,mul_assoc]

def affineSpace (m : ℕ) : Submodule ℝ (Cube m Sphere → ℝ) where
  carrier := {f | SeparatelyAffine f}
  zero_mem' := fun _ _ => ⟨0,0,fun _ => by simp [dot3]⟩
  add_mem' := fun hf hg => sum_affine hf hg
  smul_mem' := fun r _ hf => scale_affine hf r

theorem synthesis_sum (c : Word m → ℝ) :
    synthesis c = ∑ s, c s • monomial s := by
  funext x
  simp [synthesis,sum_apply]

theorem synthesis_in_span (c : Word m → ℝ) :
    synthesis c ∈ Submodule.span ℝ (Set.range (monomial (m := m))) := by
  rw [synthesis_sum]
  apply Submodule.sum_mem
  exact fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s,rfl⟩)

theorem cartesian_span (m : ℕ) :
    affineSpace m = Submodule.span ℝ (Set.range (monomial (m := m))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro f hf
    exact (synthesis_coefficients m f hf) ▸ synthesis_in_span (coefficients m f)
  rintro _ ⟨s,rfl⟩
  exact monomial_affine s

theorem synthesis_affine (c : Word m → ℝ) : SeparatelyAffine (synthesis c) := by
  change synthesis c ∈ affineSpace m
  rw [cartesian_span]
  exact synthesis_in_span c

def cartesianEquiv (m : ℕ) : (Word m → ℝ) ≃ₗ[ℝ] affineSpace m where
  toFun c := ⟨synthesis c,synthesis_affine c⟩
  invFun f := coefficients m f.val
  left_inv := coefficients_synthesis m
  right_inv f := Subtype.ext (synthesis_coefficients m f.val f.property)
  map_add' c d := Subtype.ext (funext fun x => by
    change synthesis (c+d) x = synthesis c x + synthesis d x
    simp [synthesis,add_mul,sum_add_distrib])
  map_smul' r c := Subtype.ext (funext fun x => by
    change synthesis (r • c) x = r * synthesis c x
    simp [synthesis,mul_sum,mul_assoc])

theorem cartesian_finite (m : ℕ) : FiniteDimensional ℝ (affineSpace m) :=
  FiniteDimensional.of_injective (cartesianEquiv m).symm.toLinearMap
    (cartesianEquiv m).symm.injective

theorem cartesian_dimension (m : ℕ) : Module.finrank ℝ (affineSpace m) = 4^m := by
  rw [← (cartesianEquiv m).finrank_eq,Module.finrank_pi,word_count]

end
end Paper.RouteSphere
