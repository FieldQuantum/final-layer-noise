import Paper.Circuit
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Prod

/-! The manuscript samples SU(4), while the twirls in the library use U(4).
Transfer integrable, phase-invariant tests by averaging over an independent
SU(4) circuit. A fourth root is selected only at a fixed U(4) gate.
No measurability of a choice of roots or phase invariance of rounding is assumed. -/
set_option autoImplicit false
namespace Paper.SpecialUnitary
open Finset MeasureTheory TopologicalSpace FinalLayer
open Paper.HaarMeasure Paper.Circuit
noncomputable section

def special : Subgroup (Gate EdgeSpace) where
  carrier := {U | U.val.det = 1}
  one_mem' := Matrix.det_one
  mul_mem' := by
    intro U V hU hV
    change (U.val * V.val).det = 1
    rw [Matrix.det_mul, show U.val.det = 1 from hU, show V.val.det = 1 from hV, one_mul]
  inv_mem' := by
    intro U hU
    change U.val.conjTranspose.det = 1
    rw [Matrix.det_conjTranspose, show U.val.det = 1 from hU, star_one]

abbrev SU4 := ↥special

theorem det_one (U : SU4) : U.val.val.det = 1 := U.property

instance : CompactSpace SU4 := by
  have hc : IsClosed (special : Set (Gate EdgeSpace)) :=
    isClosed_eq (continuous_subtype_val.matrix_det) continuous_const
  exact ⟨isCompact_iff_isCompact_univ.mp hc.isCompact⟩

instance : BorelSpace SU4 := Subtype.borelSpace (special : Set (Gate EdgeSpace))

private def full : PositiveCompacts SU4 where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

def haarSU4 : Measure SU4 := Measure.haarMeasure full

instance : haarSU4.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure full

instance : IsProbabilityMeasure haarSU4 :=
  ⟨by simpa [haarSU4, full] using Measure.haarMeasure_self (K₀ := full)⟩

def productHaar (ι : Type) [Fintype ι] : Measure (ι → SU4) :=
  Measure.pi fun _ => haarSU4

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (productHaar ι) := by
  unfold productHaar
  infer_instance

/-- Each two-qubit unitary has a representative of determinant one. -/
theorem representative (U : Gate EdgeSpace) :
    ∃ V : SU4, ∃ z : ℂ, ‖z‖ = 1 ∧ V.val.val = z • U.val := by
  have hd : star U.val.det * U.val.det = 1 := (Matrix.det_of_mem_unitary U.prop).1
  have hn : ‖star U.val.det‖ = 1 := by
    have hm := congrArg norm hd
    rw [norm_mul, Complex.star_def, Complex.norm_conj, norm_one] at hm
    rw [Complex.star_def, Complex.norm_conj]
    nlinarith [norm_nonneg U.val.det]
  obtain ⟨θ,hθ⟩ := (Complex.norm_eq_one_iff _).mp hn
  let z := Complex.exp (↑(θ / 4) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hp : z ^ Fintype.card EdgeSpace = star U.val.det := by
    rw [show Fintype.card EdgeSpace = 4 by decide, ← hθ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hz' : star z * z = 1 := by rw [Complex.star_def, Complex.conj_mul', hz]; norm_num
  have hu : z • U.val ∈ unitary (Mat EdgeSpace) := by
    rw [unitary.mem_iff, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hz', one_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm z, hz', one_smul]
    exact U.property
  have hs : (z • U.val).det = 1 := by rw [Matrix.det_smul, hp, hd]
  exact ⟨⟨⟨z • U.val, hu⟩, hs⟩, z, hz, rfl⟩

variable {ι : Type}

def embed (S : ι → SU4) : ι → Gate EdgeSpace := fun i => (S i).val

theorem measurable_embed [Fintype ι] : Measurable (embed (ι := ι)) :=
  measurable_pi_lambda _ fun i => measurable_subtype_coe.comp (measurable_pi_apply i)

def SamePhase (V U : ι → Gate EdgeSpace) : Prop :=
  ∀ i, ∃ z : ℂ, ‖z‖ = 1 ∧ (V i).val = z • (U i).val

private theorem translated (U : ι → Gate EdgeSpace) :
    ∃ A : ι → SU4, ∀ S, SamePhase (embed (A * S)) (U * embed S) := by
  choose A z hz h using fun i => representative (U i)
  refine ⟨A, fun S i => ⟨z i, hz i, ?_⟩⟩
  change (A i).val.val * (S i).val.val = z i • ((U i).val * (S i).val.val)
  rw [h, smul_mul_assoc]

private theorem list_phase {V : Type} [DecidableEq V] (e : ι → V × V)
    {U W : ι → Gate EdgeSpace} (h : SamePhase W U) (l : List ι)
    (ψ : State V) (a : ℂ) (ha : ‖a‖ = 1) :
    ∃ b : ℂ, ‖b‖ = 1 ∧
      applyGateList (l.map fun i => ((e i).1, (e i).2, W i)) (a • ψ) =
        b • applyGateList (l.map fun i => ((e i).1, (e i).2, U i)) ψ := by
  induction l generalizing ψ a with
  | nil => exact ⟨a, ha, rfl⟩
  | cons i l ih =>
    obtain ⟨z,hz,he⟩ := h i
    have hg : applyGate (e i) (W i) (a • ψ) = (z * a) • applyGate (e i) (U i) ψ := by
      funext x
      unfold applyGate
      simp only [he, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [List.map_cons, applyGateList, List.foldl_cons, Prod.mk.eta, hg]
    exact ih _ _ (by rw [norm_mul, hz, ha, mul_one])

theorem born_eq {L d : ℕ} {U V : Fin (circuitEdges L d).length → Gate EdgeSpace}
    (h : SamePhase V U) : circuitBorn L d V = circuitBorn L d U := by
  obtain ⟨b,hb,he⟩ := list_phase (circuitEdges L d).get h
    (List.finRange _) (ketZero (Site L)) 1 norm_one
  rw [one_smul] at he
  funext x
  unfold circuitBorn circuitState zipGates bornProb
  rw [he, Pi.smul_apply, smul_eq_mul, norm_mul, hb, one_mul]

section
variable [Fintype ι]

private theorem left_preserving (A : ι → SU4) :
    MeasurePreserving (MeasurableEquiv.mulLeft A) (productHaar ι) (productHaar ι) :=
  measurePreserving_pi (fun _ => haarSU4) (fun _ => haarSU4)
    (fun i => measurePreserving_mul_left haarSU4 (A i))

/-- Appending the independent special-unitary gates on the right preserves U(4) Haar. -/
private theorem mix_preserving :
    MeasurePreserving (fun x : (ι → SU4) × (ι → Gate EdgeSpace) => x.2 * embed x.1)
      ((productHaar ι).prod (circuitHaar ι)) (circuitHaar ι) := by
  let mix := fun x : (ι → SU4) × (ι → Gate EdgeSpace) => x.2 * embed x.1
  have hm : Measurable mix := measurable_snd.mul (measurable_embed.comp measurable_fst)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have he (S : ι → SU4) : circuitHaar ι (Prod.mk S ⁻¹' (mix ⁻¹' s)) = circuitHaar ι s := by
    have hmp : MeasurePreserving (fun U => U * embed S) (circuitHaar ι) (circuitHaar ι) :=
      measurePreserving_pi (fun _ => haarU4) (fun _ => haarU4)
        (fun i => measurePreserving_mul_right haarU4 ((S i).val))
    exact hmp.measure_preimage hs.nullMeasurableSet
  change (∫⁻ S, circuitHaar ι (Prod.mk S ⁻¹' (mix ⁻¹' s)) ∂productHaar ι) = _
  simp only [he, lintegral_const, measure_univ, mul_one]

/-- Any fixed left factors are allowed, e.g. arbitrary final measurement rotations.
Integrability on the subgroup follows from Fubini and translation, not from
restricting a U(4) almost-everywhere assertion to a null set. -/
theorem transfer {f : (ι → Gate EdgeSpace) → ℝ} (hi : Integrable f (circuitHaar ι))
    (hp : ∀ V U, SamePhase V U → f V = f U) (W : ι → Gate EdgeSpace) :
    Integrable (fun S => f (W * embed S)) (productHaar ι) ∧
    (∫ S, f (W * embed S) ∂productHaar ι) = ∫ U, f U ∂circuitHaar ι := by
  let μ := circuitHaar ι
  let ν := productHaar ι
  let mix := fun x : (ι → SU4) × (ι → Gate EdgeSpace) => x.2 * embed x.1
  let g := fun S : ι → SU4 => f (embed S)
  have mp : MeasurePreserving mix (ν.prod μ) μ := mix_preserving
  have hI := (mp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have tr (U : ι → Gate EdgeSpace) :
      ∃ A, (fun S => f (U * embed S)) = g ∘ MeasurableEquiv.mulLeft A := by
    obtain ⟨A,hA⟩ := translated U
    exact ⟨A, funext fun S => (hp _ _ (hA S)).symm⟩
  have he (U : ι → Gate EdgeSpace) :
      (∫ S, f (U * embed S) ∂ν) = ∫ S, g S ∂ν := by
    obtain ⟨A,hA⟩ := tr U
    rw [hA]
    exact (left_preserving A).integral_comp' g
  constructor
  · obtain ⟨U,hU⟩ := hI.prod_left_ae.exists
    change Integrable (fun S => f (U * embed S)) ν at hU
    obtain ⟨A,hA⟩ := tr U
    obtain ⟨B,hB⟩ := tr W
    rw [hA] at hU
    rw [hB]
    exact ((left_preserving B).integrable_comp_emb (MeasurableEquiv.mulLeft B).measurableEmbedding).mpr
      (((left_preserving A).integrable_comp_emb (MeasurableEquiv.mulLeft A).measurableEmbedding).mp hU)
  · have ha : AEStronglyMeasurable f ((ν.prod μ).map mix) := by
      rw [mp.map_eq]
      exact hi.aestronglyMeasurable
    calc
      _ = ∫ S, g S ∂ν := he W
      _ = ∫ U, ∫ S, f (U * embed S) ∂ν ∂μ := by simp only [he]; simp [μ]
      _ = ∫ x, (f ∘ mix) x ∂ν.prod μ := (integral_prod_symm _ hI).symm
      _ = ∫ U, f U ∂(ν.prod μ).map mix := (integral_map mp.measurable.aemeasurable ha).symm
      _ = _ := by rw [mp.map_eq]
end

end
end Paper.SpecialUnitary
