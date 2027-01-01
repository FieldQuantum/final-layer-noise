import Paper.ReviewBlockorderCPTP
import Paper.ReviewBlockorderIdeal
import Paper.NoiseContentTensor

/-!
# Tensor products specified by abstract qubit maps

The matrix units form a product basis of the operator space.  Applying
the given local maps on each matrix unit is equivalent to the joint
Kraus formula on every matrix, including entangled density matrices.
The output is thus independent of any choice of Kraus representation.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Matrix Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete
open Paper.BasisTrace (tensor tensor_mul tensor_sum tensor_star noisyState jointKraus pureDensity)
open scoped Matrix ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def tensorAction (Φ : I → QMap) (ρ : Mat (Config I)) : Mat (Config I) :=
  ∑ a, ∑ b, ρ a b • tensor (fun i => Φ i (elementary (a i) (b i)))

omit [DecidableEq I] in
theorem matrix_unit (a b u v : Config I) :
    tensor (fun i => elementary (a i) (b i)) u v =
      if u = a ∧ v = b then 1 else 0 := by
  simp only [tensor,elementary,Matrix.of_apply,Fintype.prod_ite_zero,prod_const_one,
    funext_iff,forall_and]

theorem matrix_expand (ρ : Mat (Config I)) :
    ρ = ∑ a, ∑ b, ρ a b • tensor (fun i => elementary (a i) (b i)) := by
  ext u v
  simp [Matrix.sum_apply,matrix_unit,ite_and]

theorem noisy_product (M : I → QubitChannel) (A : I → Mat Qubit) :
    noisyState M (tensor A) = tensor (fun i => action (M i) (A i)) := by
  simp only [noisyState,jointKraus,tensor_star,tensor_mul,action,LinearMap.coe_mk,
    AddHom.coe_mk,applyChannel]
  exact (tensor_sum (fun i t =>
    (M i).kraus t * A i * star ((M i).kraus t))).symm

theorem tensor_action_eq (M : I → QubitChannel) (ρ : Mat (Config I)) :
    tensorAction (fun i => action (M i)) ρ = noisyState M ρ := by
  unfold tensorAction
  simp_rw [← noisy_product]
  conv_rhs => rw [matrix_expand ρ]
  simp only [noisyState,Finset.smul_sum,Finset.mul_sum,Finset.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

theorem tensor_positive (M : I → QubitChannel) {ρ : Mat (Config I)} (hρ : ρ.PosSemidef) :
    (noisyState M ρ).PosSemidef :=
  sum_psd _ _ fun r => hρ.mul_mul_conjTranspose_same (jointKraus M r)

theorem tensor_cptp {Φ : I → QMap} (h : ∀ i, CPTP (Φ i)) (ρ : Mat (Config I)) :
    (tensorAction Φ ρ).trace = ρ.trace ∧
    (ρ.PosSemidef → (tensorAction Φ ρ).PosSemidef) := by
  choose M _ hm using fun i => (cptp_iff (Φ i)).mp (h i)
  rw [show Φ = fun i => action (M i) from funext fun i => (hm i).symm,tensor_action_eq]
  exact ⟨BasisTrace.noisyState_trace _ _,tensor_positive _⟩

def measured (Φ : QMap) (ψ : State I) (x : I → Bool) :=
  (tensorAction (fun _ => Φ) (pureDensity ψ) (configBoolEquiv I x) (configBoolEquiv I x)).re

theorem measured_eq (N : QubitChannel) (ψ : State I) :
    measured (action N) ψ = noisyBorn N ψ := by
  funext x
  rw [measured,tensor_action_eq (fun _ => N),physical]

theorem readout_of_cptp {Φ : QMap} (h : CPTP Φ) :
    ∃ N : QubitChannel, N.k = 4 ∧ action N = Φ ∧ effect0 N = outputEffect Φ ∧
      (Φ 1 ≠ 1 → 0 < gammaEff N) ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (ψ : State J),
      measured Φ ψ = noisyBorn N ψ := by
  obtain ⟨N,hk,rfl⟩ := (cptp_iff _).mp h
  exact ⟨N,hk,rfl,(action_effect N).symm,nonunital_gammaEff_pos N,fun ψ => measured_eq N ψ⟩

end
end Paper.ReviewBlockorder
