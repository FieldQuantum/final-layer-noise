import Paper.NoiseContentTensor
import Paper.WalshProductSpectrum
import Paper.FigureOne
import Paper.BlochRateExamples

/-!
# Readout example in the arXiv main text, line 329

The full output law of amplitude damping is obtained by sampling the
ideal marginal on the retained set and deterministically padding by zero.
The calculation is linear in the input matrix, including all mixed and
entangled states. It never requires choosing a basis for a degenerate effect.
-/

set_option autoImplicit false
namespace Paper.NewApplications
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.BasisTrace (readoutProjector noisyState)
open Paper.NoiseContent (measured)
open Paper.Sampler (marginalDist pad)
noncomputable section

variable {γ : ℝ} {I : Type} [Fintype I] [DecidableEq I]

theorem damping_unital_iff (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    applyChannel (amplitudeDampingChannel γ h0 h1) 1 = 1 ↔ γ = 0 := by
  rw [FigureOne.damping_matrix]
  constructor
  · intro h
    have he := congrArg (fun A : Mat Qubit => A 0 0) h
    simpa using he
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]

theorem damping_effect (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    effect0 (amplitudeDampingChannel γ h0 h1) = diagonal ![1, (γ : ℂ)] := by
  have hsq : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt h0]
  ext i j
  unfold effect0 adjointChannel amplitudeDampingChannel
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, proj0, hsq]

/-- Diagonal input effects yield a classical transition on the input diagonal.
No independence of the input bits is needed. -/
theorem diagonal_readout (N : I → QubitChannel) (u v : I → ℝ)
    (hd : ∀ i, effect0 (N i) = diagonal ![(u i : ℂ), (v i : ℂ)]) (ρ : Mat (Config I)) :
    measured (noisyState N ρ) =
      push (measured ρ) (fun y x => ∏ i, readout (u i) (v i) (y i) (x i)) := by
  funext x
  let f := fun i (a : Qubit) => (readout (u i) (v i) (qubitToBool a) (x i) : ℂ)
  have he (i : I) : adjointChannel (N i) (readoutProjector x i) = diagonal (f i) := by
    have hc : effect1 (N i) = 1 - effect0 (N i) := by
      rw [eq_sub_iff_add_eq, add_comm, effect0_add_effect1]
    have ht : adjointChannel (N i) (readoutProjector x i) =
        if x i then effect1 (N i) else effect0 (N i) := by
      unfold readoutProjector
      split <;> rfl
    rw [ht,hc,hd]
    ext a b
    cases hb : x i <;> fin_cases a <;> fin_cases b <;>
      simp [f,hb,readout,bit,qubitToBool,Matrix.one_apply]
  rw [measured, ← BasisTrace.trace_projector x (noisyState N ρ), BasisTrace.noisyState_dual]
  simp_rw [he]
  rw [WalshProduct.tensor_diagonal, Matrix.trace, ← Equiv.sum_comp (configBoolEquiv I),
    Complex.re_sum, push]
  refine sum_congr rfl fun y _ => ?_
  have hb (i : I) : qubitToBool (configBoolEquiv I y i) = y i := by
    cases h : y i <;> simp [configBoolEquiv, boolToQubit, qubitToBool, h]
  simp only [Matrix.diag_apply,Matrix.diagonal_mul,f,hb,← Complex.ofReal_prod,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, measured, mul_comm]

theorem pad_zeros (S : Finset I) (z : ↥(univ \ S) → Bool) (x : I → Bool) :
    fillKernel 1 S z x = if x = pad (univ \ S) z then 1 else 0 := by
  have hp (i : I) (hi : i ∈ S) : pad (univ \ S) z i = false := by
    simp [pad,hi]
  by_cases hx : x = pad (univ \ S) z
  · subst x
    have ha : Paper.Sampler.agreeOn (univ \ S) (pad (univ \ S) z) (pad (univ \ S) z) :=
      fun _ _ => rfl
    simp [fillKernel,ha,prod_eq_one (s := S) (f := fun i => bit 1 (pad (univ \ S) z i))
      (fun i hi => by simp [hp i hi, bit])]
  rw [if_neg hx,fillKernel]
  split
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have hS : i ∈ S := by
      by_contra hh
      exact hi (h i (by simp [hh]))
    have hb : x i = true := by
      rw [hp i hS] at hi
      simpa using hi
    rw [prod_eq_zero hS (show bit 1 (x i) = 0 by simp [bit,hb]), mul_zero]
  next => exact zero_mul _

/-- At both endpoints and in the interior the mask is Bernoulli with
parameter γ. The ket corresponding to zero is encoded by false. -/
theorem damping_mask (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ρ : Mat (Config I)) :
    measured (noisyState (fun _ => amplitudeDampingChannel γ h0 h1) ρ) =
      push (maskWeight γ) (fun S =>
        push (marginalDist (measured ρ) (univ \ S))
          (fun z x => if x = pad (univ \ S) z then 1 else 0)) := by
  rw [diagonal_readout _ (fun _ => 1) (fun _ => γ) (fun _ => by
    simpa using damping_effect h0 h1)]
  have step (a b : Bool) :
      readout 1 γ a b = γ * bit 1 b + (1-γ) * (if a = b then 1 else 0) := by
    cases a <;> cases b <;> simp [readout,bit]
  have he (S : Finset I) :
      (fun (z : ↥(univ \ S) → Bool) x => if x = pad (univ \ S) z then (1:ℝ) else 0) =
      fillKernel 1 S := funext fun z => funext fun x => (pad_zeros S z x).symm
  funext y
  simp_rw [he]
  rw [push, push]
  simp_rw [step,prod_add,powerset_univ,mul_sum,push_marginalDist_fillKernel]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  unfold maskWeight retained
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const]
  ring

open Paper.BasisTrace (rotateChannel)
open Paper.BlochRate (damping_rate damping_all_bases exists_basis)

/-- The achievable effective noise contents fill a closed interval.
Its endpoints coincide only for zero or complete damping. -/
theorem damping_rates (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (r : ℝ) :
    (∃ V : Gate Qubit, gammaEff (rotateChannel (amplitudeDampingChannel γ h0 h1) V) = r) ↔
      1 - Real.sqrt (1-γ) ≤ r ∧ r ≤ γ := by
  constructor
  · rintro ⟨V,rfl⟩
    exact (damping_all_bases h0 h1 V).2
  rintro ⟨hr,hr'⟩
  by_cases he : 1 - Real.sqrt (1-γ) = γ
  · obtain ⟨_,hl,hu⟩ := damping_all_bases h0 h1 1
    exact ⟨1,by linarith⟩
  have hp : 0 < γ := lt_of_le_of_ne h0 (by
    intro h
    apply he
    simp [← h])
  have hq : γ < 1 := lt_of_le_of_ne h1 (by
    intro h
    apply he
    simp [h])
  have hd : 0 < γ * (1-γ) := mul_pos hp (sub_pos.mpr hq)
  let t := ((1-r)^2 - (1-γ)^2) / (γ*(1-γ))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀
    (sub_nonneg.mpr h1) (sub_le_sub_left hr' 1) 2)) hd.le
  have ht' : t ≤ 1 := by
    have hb := pow_le_pow_left₀ (sub_nonneg.mpr (hr'.trans h1))
      (show 1-r ≤ Real.sqrt (1-γ) by linarith) 2
    rw [Real.sq_sqrt (sub_nonneg.mpr h1)] at hb
    exact (div_le_one hd).mpr (by nlinarith)
  let v : Fin 3 → ℝ := ![Real.sqrt t, 0, Real.sqrt (1-t)]
  have hv : normSq3 v = 1 := by
    simp [v, normSq3, Fin.sum_univ_three, Real.sq_sqrt ht, Real.sq_sqrt (sub_nonneg.mpr ht')]
  obtain ⟨V,hV⟩ := exists_basis hv
  refine ⟨V,?_⟩
  have hs : (1-γ) * t + (1-γ)^2 * (1-t) = (1-r)^2 := by
    have heq : t*(γ*(1-γ)) = (1-r)^2 - (1-γ)^2 := div_mul_cancel₀ _ hd.ne'
    linear_combination heq
  rw [damping_rate,hV]
  simp [v,Real.sq_sqrt ht,Real.sq_sqrt (sub_nonneg.mpr ht'),hs,
    Real.sqrt_sq (sub_nonneg.mpr (hr'.trans h1))]

/-- For a fixed nontrivial strength, the readout basis really changes
the effective replacement probability, as claimed at line 331. -/
theorem basis_sensitive (h0 : 0 < γ) (h1 : γ < 1) :
    let N := amplitudeDampingChannel γ h0.le h1.le
    ∃ V W : Gate Qubit,
      gammaEff (rotateChannel N V) = 1 - Real.sqrt (1-γ) ∧
      gammaEff (rotateChannel N W) = γ ∧
      gammaEff (rotateChannel N V) < gammaEff (rotateChannel N W) := by
  intro N
  have h : 1 - Real.sqrt (1-γ) < γ := by
    have hp : 0 < γ * (1-γ) := mul_pos h0 (sub_pos.mpr h1)
    have hs : 1-γ < Real.sqrt (1-γ) :=
      (Real.lt_sqrt (sub_nonneg.mpr h1.le)).mpr (by nlinarith)
    linarith
  obtain ⟨V,hV⟩ := (damping_rates h0.le h1.le _).mpr ⟨le_rfl,h.le⟩
  obtain ⟨W,hW⟩ := (damping_rates h0.le h1.le _).mpr ⟨h.le,le_rfl⟩
  exact ⟨V,W,hV,hW,hV.trans_lt (h.trans_eq hW.symm)⟩

end
end Paper.NewApplications
