import Paper.CycleCircuitWalshPhysical

/-!
# SM S3, normalized restricted determinants

The record indexes every measured spin other than the two endpoints.
The two unused endpoint signs give four copies of each record in the
uniform average over the measured set. This holds for signed restrictions.
-/
set_option autoImplicit false
namespace Paper.ReviewWhole
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.CircuitDisintegration Paper.CoarseGrid Paper.SpecialUnitary
open Paper.CycleCircuit Paper.CycleCircuit.WalshCost
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I}

def outside (i j : I) := univ \ {i,j}

def fillEnds (i j : I) (z : ↥(outside i j) → Bool) (a b : Bool) : I → Bool :=
  Function.update (Function.update (Sampler.pad (outside i j) z) i a) j b

def recordEquiv (hij : i ≠ j) :
    (I → Bool) ≃ ((↥(outside i j) → Bool) × Bool × Bool) where
  toFun z := (fun k => z k.1,z i,z j)
  invFun z := fillEnds i j z.1 z.2.1 z.2.2
  left_inv z := by
    funext k
    by_cases hj : k = j
    · subst k
      simp [fillEnds]
    by_cases hi : k = i
    · subst k
      simp [fillEnds,hij]
    simp [fillEnds,hj,hi,Sampler.pad,outside]
  right_inv z := by
    apply Prod.ext
    · funext k
      have h := k.2
      simp only [outside,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or] at h
      simp [fillEnds,h.1,h.2,Sampler.pad,k.2]
    · simp [fillEnds,hij]

theorem four_records (hij : i ≠ j) (f : (I → Bool) → ℝ) :
    (∑ z, f (reset z i j)) =
      4 * ∑ z, f (reset (Sampler.pad (outside i j) z) i j) := by
  have h (z : ↥(outside i j) → Bool) (a b : Bool) :
      reset (fillEnds i j z a b) i j = reset (Sampler.pad (outside i j) z) i j := by
    funext x
    by_cases hj : x = j
    · subst x
      simp [reset]
    by_cases hi : x = i
    · subst x
      simp [reset,hij]
    simp [reset,fillEnds,hi,hj]
  rw [← Equiv.sum_comp (recordEquiv hij).symm (fun z => f (reset z i j)),
    Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [recordEquiv,Equiv.coe_fn_symm_mk,h,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

def bitD (m : Finset I → ℝ) (i j : I) (g : SupportPair I → ℝ)
    (z : ↥(outside i j) → Bool) : ℝ :=
  D (exterior m (Sampler.pad (outside i j) z) i j) i j g / ((2:ℝ)^Fintype.card I)^2

theorem bit_sum (m : Finset I → ℝ) (hij : i ≠ j) (g : SupportPair I → ℝ) :
    (∑ z, √|bitD m i j g z|) =
      (1/4:ℝ) * ∫ z, √|D (exterior m z i j) i j g| ∂unifBool I := by
  have hx := four_records hij (fun z => √|D (signed m z) i j g|)
  rw [integral_unifBool]
  simp only [bitD,WalshCost.exterior,abs_div,abs_of_nonneg (sq_nonneg ((2:ℝ)^Fintype.card I)),Real.sqrt_div (abs_nonneg _),
    Real.sqrt_sq (show 0 ≤ (2:ℝ)^Fintype.card I by positivity),← sum_div,hx]
  ring

variable {L d : ℕ} {M : Finset (Site L)}

def bitSum (d : ℕ) (R : Site L → Gate Qubit) (M : Finset (Site L))
    (i j : ↥M) (g : SupportPair ↥M → ℝ) (S : Index standard L d → SU4) :=
  ∑ z, √|bitD (walsh (Local.Plan.subLaw M (measurement standard L d R S))) i j g z|

theorem bit_normalization (hL : 2 ≤ L) (hd : 4 ≤ d) (R : Site L → Gate Qubit)
    {i j : ↥M} (hij : i ≠ j) (g : SupportPair ↥M → ℝ) :
    Integrable (bitSum d R M i j g) (productHaar (Index standard L d)) ∧
    (∫ S, bitSum d R M i j g S ∂productHaar (Index standard L d)) =
      (1/4:ℝ) * Lcost d R M i j g := by
  have h := (WalshCost.transfer hL hd R (fun m z => Real.sqrt |D (exterior m z i j) i j g|)
    (root_integrable (WalshCost.flip L d M) (measurable_signs L d M) i j g)).1
  have he : bitSum d R M i j g =
      fun S => (1/4:ℝ) * lawMean M (fun m z => Real.sqrt |D (exterior m z i j) i j g|)
        (measurement standard L d R S) := funext fun _ => bit_sum _ hij g
  rw [he,integral_const_mul]
  exact ⟨h.const_mul _,rfl⟩

/-- Methods, Eq. defect-cost, with the determinant in bit probabilities. -/
theorem physical_defect_cost (hd : Local.threshold ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (R : Site L → Gate Qubit) {i j : ↥M} (hij : i ≠ j)
    (W : Labels) (hw : W ⊆ grid (N_of_Ld L d)) :
    (∫ S, bitSum d R M i j (fun p => ∏ v ∈ W, defectWeight d M v p) S
      ∂productHaar (Index standard L d)) ≤ 2 * exp (-(d:ℝ)/10000000 * W.card) := by
  obtain ⟨hL,hd₄⟩ := WalshCost.size hd hN
  rw [(bit_normalization hL hd₄ R hij _).2]
  linarith only [physical_joint hd hN R i j W hw]

end
end Paper.ReviewWhole
