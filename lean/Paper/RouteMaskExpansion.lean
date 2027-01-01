import Paper.RouteMask

/-!
# Expanding the readout effects over loss masks in SM S5

Each of the two summands in a qubit effect is chosen independently at
the operator level. Multiplication by any input matrix and taking the
trace preserve the sum, without decomposing the input into pure states.
-/

set_option autoImplicit false
namespace Paper.RouteMask
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.Sampler
open Paper.BasisTrace Paper.NoiseContent
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- In the tensor expansion S indexes exactly the identity terms. -/
theorem tensor_split (g ν : I → ℝ) (A : I → Mat Qubit) :
    tensor (fun i => ((g i * ν i : ℝ) : ℂ) • (1 : Mat Qubit) +
        ((1 - g i : ℝ) : ℂ) • A i) =
      ∑ S : Finset I,
        (((∏ i ∈ S, g i) * (∏ i ∈ univ \ S, (1-g i)) * (∏ i ∈ S, ν i) : ℝ) : ℂ) •
          tensor (fun i => if i ∈ S then 1 else A i) := by
  ext a b
  simp only [tensor,Matrix.of_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul]
  rw [prod_add,powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  have he (i : I) : (if i ∈ S then 1 else A i) (a i) (b i) =
      if i ∈ S then (1 : Mat Qubit) (a i) (b i) else A i (a i) (b i) := by
    split <;> rfl
  simp_rw [he]
  rw [prod_ite,filter_mem_eq_inter,univ_inter,← sdiff_eq_filter]
  simp only [Complex.ofReal_mul,Complex.ofReal_prod,prod_mul_distrib]
  ring

/-- The local effect for the reported bit, with the scalar term first. -/
theorem local_split (N : QubitChannel) (b : Bool) :
    (if b then effect1 N else effect0 N) =
      ((gammaEff N * bit (fillBias N) b : ℝ) : ℂ) • (1 : Mat Qubit) +
      ((1-gammaEff N : ℝ) : ℂ) •
        (star (eigenUnitary N).val * (if b then proj1 else proj0) * (eigenUnitary N).val) := by
  rw [add_comm]
  cases b
  · exact (concrete_effects_decomposition N).1
  · exact (concrete_effects_decomposition N).2

/-- The product operator identity also permits distinct channels at
the different sites. -/
theorem site_effect_expansion (M : I → QubitChannel) (x : I → Bool) :
    tensor (fun i => if x i then effect1 (M i) else effect0 (M i)) =
      ∑ S : Finset I,
        (((∏ i ∈ S, gammaEff (M i)) * (∏ i ∈ univ \ S, (1-gammaEff (M i))) *
          (∏ i ∈ S, bit (fillBias (M i)) (x i)) : ℝ) : ℂ) •
        maskedEffect (fun i => eigenUnitary (M i)) S x := by
  simp_rw [local_split]
  exact tensor_split (fun i => gammaEff (M i)) (fun i => bit (fillBias (M i)) (x i))
    (fun i => star (eigenUnitary (M i)).val * readoutProjector x i * (eigenUnitary (M i)).val)

/-- The two cardinality powers arise from identical coefficients at
every site in S and its complement. -/
theorem effect_expansion (N : QubitChannel) (x : I → Bool) :
    tensor (fun i => if x i then effect1 N else effect0 N) =
      ∑ S : Finset I,
        ((gammaEff N ^ S.card * (1-gammaEff N) ^ (Fintype.card I - S.card) *
          (∏ i ∈ S, bit (fillBias N) (x i)) : ℝ) : ℂ) •
        maskedEffect (fun _ => eigenUnitary N) S x := by
  simpa only [prod_const,card_sdiff (subset_univ _),card_univ] using
    site_effect_expansion (fun _ => N) x

/-- Trace duality identifies the measured diagonal with the physical
product of the adjoint-channel effects, for any input matrix. -/
theorem measured_entry (M : I → QubitChannel) (ρ : Mat (Config I)) (x : I → Bool) :
    noisyState M ρ (configBoolEquiv I x) (configBoolEquiv I x) =
      (ρ * tensor (fun i => if x i then effect1 (M i) else effect0 (M i))).trace := by
  rw [← trace_projector x (noisyState M ρ),noisyState_dual,Matrix.trace_mul_comm]
  have he (i : I) : adjointChannel (M i) (readoutProjector x i) =
      if x i then effect1 (M i) else effect0 (M i) := by
    unfold readoutProjector
    split <;> rfl
  rw [funext he]

/-- The full complex trace splits term by term with the same masks. -/
theorem trace_expansion (N : QubitChannel) (ρ : Mat (Config I)) (x : I → Bool) :
    (ρ * tensor (fun i => if x i then effect1 N else effect0 N)).trace =
      ∑ S : Finset I,
        ((gammaEff N ^ S.card * (1-gammaEff N) ^ (Fintype.card I - S.card) : ℝ) : ℂ) *
          (ρ * maskedEffect (fun _ => eigenUnitary N) S x).trace *
            ((∏ i ∈ S, bit (fillBias N) (x i) : ℝ) : ℂ) := by
  rw [effect_expansion,Finset.mul_sum,Matrix.trace_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.ofReal_mul,mul_right_comm]

/-- SM 2001–2006 by trace linearity. Positivity and normalization are
only needed to interpret the resulting real numbers as probabilities. -/
theorem mixed_expansion (N : QubitChannel) (ρ : Mat (Config I)) (x : I → Bool) :
    measured (noisyState (fun _ => N) ρ) x =
      ∑ S : Finset I,
        gammaEff N ^ S.card * (1-gammaEff N) ^ (Fintype.card I - S.card) *
          marginalDist (rotatedLaw (fun _ => eigenUnitary N) ρ)
            (univ \ S) (Paper.Sampler.restrict (univ \ S) x) *
              ∏ i ∈ S, bit (fillBias N) (x i) := by
  rw [measured,measured_entry,trace_expansion,Complex.re_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← trace_marginal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]

end
end Paper.RouteMask
