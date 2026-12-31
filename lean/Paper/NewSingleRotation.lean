import Paper.NewSingleAxes

/-!
# S4. Inserting the literal SU(2) rotations

On a last two-qubit gate the two tensor factors each have determinant one.
No central phase is needed, even for a test of the gate tuple itself.
-/
set_option autoImplicit false
namespace Paper.NewSingle
open MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.SpecialUnitary Paper.ReviewMaskavg
open Paper.DepthGeometry (Cyclic)
open Paper.SingleSiteConcrete (blockSingles)
open scoped Kronecker
noncomputable section

variable {σ : ℕ → Fin 4} {L d m : ℕ}

def embed2 (x : Cube m SU2) : Cube m (Gate Qubit) := fun j => (x j).val

theorem embed2_measurable (m : ℕ) : Measurable (embed2 (m := m)) :=
  measurable_pi_lambda _ fun j => measurable_subtype_coe.comp (measurable_pi_apply j)

theorem two_wires (A B : Gate Qubit) (ha : A.val.det = 1) (hb : B.val.det = 1) :
    (liftLeft A * liftRight B).val = A.val ⊗ₖ B.val ∧
    (liftLeft A * liftRight B).val.det = 1 := by
  have h : (liftLeft A * liftRight B).val = A.val ⊗ₖ B.val := by
    change (A.val ⊗ₖ (1 : Mat Qubit)) * ((1 : Mat Qubit) ⊗ₖ B.val) = _
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  exact ⟨h,by rw [h,Matrix.det_kronecker,ha,hb,one_pow,mul_one]⟩

variable (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
variable (V : Finset (Site L)) (enum : Fin m ≃ ↥V)

theorem exact_factor (x : Cube m SU2) (k : Index σ L d) :
    (cycleFactors hσ hL hd V enum (embed2 x) k).val =
      absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd)
        (blockSingles V enum (embed2 x)) k := by
  let A := absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd)
        (blockSingles V enum (embed2 x)) k
  have hb (v : Site L) : (blockSingles V enum (embed2 x) v).val.det = 1 := by
    unfold blockSingles
    split
    · exact det_SU2 _
    · exact Matrix.det_one
  have he : A.val.det = 1 := by
    unfold A absorbFactor
    dsimp only
    apply (two_wires _ _ ?_ ?_).2
    · split
      · exact hb _
      · exact Matrix.det_one
    · split
      · exact hb _
      · exact Matrix.det_one
  apply Subtype.ext
  change detCorrection A • A.val = A.val
  simp [detCorrection, he]

/-- For any integrable gate statistic the inserted product Haar SU(2)
family leaves the mean unchanged in either integration order. -/
theorem rotation_mean {f : (Index σ L d → SU4) → ℝ}
    (hf : Integrable f (productHaar _)) :
    let R := leftAction (cycleFactors hσ hL hd V enum ∘ embed2)
    let ν := productHaar (Index σ L d)
    let μ := axes haarSU2 m
    MeasurePreserving (fun p => R p.2 p.1) (ν.prod μ) ν ∧
    Integrable (fun p => f (R p.2 p.1)) (ν.prod μ) ∧
    (∫ u, f u ∂ν) = ∫ x, ∫ u, f (R x u) ∂ν ∂μ ∧
    (∫ x, ∫ u, f (R x u) ∂ν ∂μ) = ∫ u, ∫ x, f (R x u) ∂μ ∂ν ∧
    (∀ x u k, (R x u k).val =
      absorbFactor (edges σ L d) (edges_touching_nonempty hσ hL hd)
        (blockSingles V enum (embed2 x)) k * (u k).val) := by
  intro R ν μ
  have hcoe : Measurable (fun U : SU4 => U.val) := measurable_subtype_coe
  letI : MeasurableMul₂ SU4 :=
    ⟨((hcoe.comp measurable_fst).mul (hcoe.comp measurable_snd)).subtype_mk
      (p := fun U => U ∈ special) (h := fun p => special.mul_mem p.1.property p.2.property)⟩
  have hm := product_left_meas ((cycleFactors_measurable hσ hL hd V enum).comp
    (embed2_measurable m))
  have hr := product_left haarSU4 (cycleFactors hσ hL hd V enum ∘ embed2)
  have hp := random_preserving (μ := μ) hm hr
  obtain ⟨h₁,h₂⟩ := random_mean (μ := μ) hm hr hf
  refine ⟨hp,(hp.integrable_comp hf.aestronglyMeasurable).mpr hf,h₁,h₂,?_⟩
  intro x u k
  change (cycleFactors hσ hL hd V enum (embed2 x) k).val * (u k).val = _
  rw [exact_factor]

end
end Paper.NewSingle
