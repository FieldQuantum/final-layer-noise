import Paper.ReviewDeletionNorm
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The one-site conditional density formula in S7

Leave one qubit unmeasured and measure all other qubits after
their channels. A fixed diagonal block is an unnormalized conditional
density, even when the probability of that block is zero.
-/
set_option autoImplicit false
namespace Paper.BasisTrace.Conditional
open Finset Matrix FinalLayer Paper.Circuit Paper.ChannelsConcrete
open scoped ComplexOrder Matrix.L2OpNorm
noncomputable section

variable {I : Type} [DecidableEq I] (u : I)

abbrev Rest := {j : I // j ≠ u}
abbrev Record := Rest u → Bool

def splitBits : Bool × Record u ≃ (I → Bool) :=
  (Equiv.piSplitAt u (fun _ => Bool)).symm

def splitWire : Qubit × Record u ≃ Config I :=
  (Equiv.prodCongr (Equiv.refl Qubit) (configBoolEquiv (Rest u))).trans
    (Equiv.piSplitAt u (fun _ => Qubit)).symm

@[simp] theorem splitBits_at (b : Bool) (z : Record u) :
    splitBits u (b,z) u = b := by simp [splitBits,Equiv.piSplitAt]

@[simp] theorem splitBits_ne (b : Bool) (z : Record u) (j : Rest u) :
    splitBits u (b,z) j = z j := by simp [splitBits,Equiv.piSplitAt,j.property]

@[simp] theorem splitWire_at (a : Qubit) (z : Record u) :
    splitWire u (a,z) u = a := by simp [splitWire,Equiv.piSplitAt]

@[simp] theorem splitWire_ne (a : Qubit) (z : Record u) (j : Rest u) :
    splitWire u (a,z) j = boolToQubit (z j) := by
  simp [splitWire, Equiv.piSplitAt, j.property, configBoolEquiv]

def outside (z : Record u) (A : Mat Qubit) (i : I) : Mat Qubit :=
  if h : i = u then A else readoutProjector z ⟨i,h⟩

private theorem projector (s t z : Bool) :
    (if z then proj1 else proj0) (boolToQubit s) (boolToQubit t) =
      if s = z ∧ t = z then 1 else 0 := by
  cases s <;> cases t <;> cases z <;> simp [boolToQubit,proj0,proj1]

variable [Fintype I]

theorem outside_apply (A : Mat Qubit) (a b : Qubit) (z s t : Record u) :
    tensor (outside u z A) (splitWire u (a,s)) (splitWire u (b,t)) =
      if s = z ∧ t = z then A a b else 0 := by
  have h (j : Rest u) :
      outside u z A j (splitWire u (a,s) j) (splitWire u (b,t) j) =
        if s j = z j ∧ t j = z j then 1 else 0 := by
    rw [splitWire_ne,splitWire_ne,outside,dif_neg j.property]
    exact projector _ _ _
  rw [tensor,of_apply]
  split
  next hst =>
    rw [prod_eq_single u]
    · simp [outside]
    · intro i _ hi
      rw [h ⟨i,hi⟩]
      simp [hst.1,hst.2]
    · exact fun h' => (h' (mem_univ u)).elim
  next hst =>
    obtain ⟨i,hi⟩ : ∃ i, ¬(s i = z i ∧ t i = z i) := by
      by_contra! he
      exact hst ⟨funext fun i => (he i).1,funext fun i => (he i).2⟩
    exact prod_eq_zero (mem_univ i.val) ((h i).trans (if_neg hi))

def block (ρ : Mat (Config I)) (z : Record u) : Mat Qubit :=
  ρ.submatrix (fun a => splitWire u (a,z)) (fun a => splitWire u (a,z))

theorem block_trace (ρ : Mat (Config I)) (z : Record u) (A : Mat Qubit) :
    (tensor (outside u z A) * ρ).trace = (A * block u ρ z).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  rw [← Equiv.sum_comp (splitWire u),Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [← Equiv.sum_comp (splitWire u),Fintype.sum_prod_type]
  simp [outside_apply, block,ite_and,Finset.sum_comm]

/-- All channels except the one at the distinguished wire. -/
def partialChannels (M : I → QubitChannel) : I → QubitChannel :=
  Function.update M u (unitaryChannel 1)

def density (M : I → QubitChannel) (ψ : State I) (z : Record u) : Mat Qubit :=
  block u (noisyState (partialChannels u M) (pureDensity ψ)) z

private theorem noisy_pos (E : I → QubitChannel) (ψ : State I) :
    (noisyState E (pureDensity ψ)).PosSemidef := by
  have hψ : (pureDensity ψ).PosSemidef := by
    let A : Matrix (Config I) Unit ℂ := of fun x _ => ψ x
    have he : pureDensity ψ = A * Aᴴ := by
      ext x y
      simp [Matrix.mul_apply,pureDensity,A]
    rw [he]
    exact posSemidef_self_mul_conjTranspose A
  unfold noisyState
  induction (univ : Finset (∀ i, Fin (E i).k)) using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero (n := Config I) (R := ℂ))
  | @insert r s hr ih =>
    rw [sum_insert hr]
    exact (hψ.mul_mul_conjTranspose_same _).add ih

theorem density_positive (M : I → QubitChannel) (ψ : State I) (z : Record u) :
    (density u M ψ z).PosSemidef := (noisy_pos _ _).submatrix _

theorem total_trace (M : I → QubitChannel) (ψ : State I) (hψ : normSqState ψ = 1) :
    (∑ z, (density u M ψ z).trace) = 1 := by
  let ρ := noisyState (partialChannels u M) (pureDensity ψ)
  have he : ρ.trace = 1 := by
    unfold ρ
    rw [noisyState_trace,pureDensity_trace,hψ,Complex.ofReal_one]
  rw [← he, Matrix.trace,←Equiv.sum_comp (splitWire u),Fintype.sum_prod_type,sum_comm]
  rfl

theorem density_probability (M : I → QubitChannel) (ψ : State I)
    (N : QubitChannel) (b : Bool) (z : Record u) :
    hybridNoisyBorn (Function.update M u N) ψ (splitBits u (b,z)) =
      ((if b then effect1 N else effect0 N) * density u M ψ z).trace.re := by
  let E := Function.update M u N
  have he :
      (fun i => adjointChannel (partialChannels u M i)
        (outside u z (if b then effect1 N else effect0 N) i)) =
      (fun i => if splitBits u (b,z) i then effect1 (E i) else effect0 (E i)) := by
    funext i
    by_cases hi : i = u
    · subst i
      have h1 : (1 : Gate Qubit).val = (1 : Mat Qubit) := rfl
      rw [partialChannels,Function.update_self]
      simp [outside,E,adjointChannel,unitaryChannel,h1]
    · rw [partialChannels, Function.update_of_ne hi, outside,dif_neg hi,
        splitBits_ne u b z ⟨i,hi⟩]
      simp [E,hi,readoutProjector,apply_ite (adjointChannel (M i)),effect0,effect1]
  rw [density,←block_trace,noisyState_dual,he,trace_pureDensity]
  rfl

theorem trace_norm_real {A ρ : Mat Qubit} (hA : A.IsHermitian) (hρ : ρ.PosSemidef) :
    |(A * ρ).trace.re| = ‖(A*ρ).trace‖ := by
  have hr : (((A*ρ).trace.re : ℝ) : ℂ) = (A*ρ).trace := by
    apply Complex.conj_eq_iff_re.mp
    rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,
      hρ.1.eq,hA.eq,trace_mul_comm]
  exact (Complex.norm_real _).symm.trans (congrArg norm hr)

theorem tv_formula (M : I → QubitChannel) (ψ : State I) (N : QubitChannel) :
    tv (hybridNoisyBorn (Function.update M u N) ψ) (hybridNoisyBorn M ψ) =
      ∑ z : Record u, ‖((effect0 N - effect0 (M u)) * density u M ψ z).trace‖ := by
  have hp (b : Bool) (z : Record u) :
      hybridNoisyBorn M ψ (splitBits u (b,z)) =
        ((if b then effect1 (M u) else effect0 (M u)) * density u M ψ z).trace.re := by
    simpa using density_probability u M ψ (M u) b z
  have he : effect1 N - effect1 (M u) = -(effect0 N - effect0 (M u)) := by
    rw [show effect1 N = 1 - effect0 N by rw [←effect0_add_effect1 N]; abel,
      show effect1 (M u) = 1 - effect0 (M u) by rw [←effect0_add_effect1 (M u)]; abel]
    abel
  unfold tv
  rw [←Equiv.sum_comp (splitBits u),Fintype.sum_prod_type,sum_comm, Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_bool]
  simp only [density_probability,hp,Bool.false_eq_true, ↓reduceIte,
    ←Complex.sub_re,←Matrix.trace_sub,←Matrix.sub_mul,he,Matrix.neg_mul,
    Matrix.trace_neg,Complex.neg_re,abs_neg]
  rw [trace_norm_real ((effect0_isHermitian N).sub (effect0_isHermitian (M u)))
    (density_positive u M ψ z)]
  ring

theorem positive_trace_bound {ρ A : Mat Qubit} (hρ : ρ.PosSemidef)
    {ν : ℝ} (hA : ‖A‖ ≤ ν) : ‖(A*ρ).trace‖ ≤ ν * ρ.trace.re := by
  let U := hρ.1.eigenvectorUnitary
  let l := hρ.1.eigenvalues
  let D := diagonal (fun i => (l i : ℂ))
  have hd : ρ = U.val * D * star U.val := hρ.1.spectral_theorem
  have ht : ρ.trace.re = ∑ i, l i := by
    rw [hd,trace_mul_cycle,unitary.coe_star_mul_self,one_mul]
    simp only [D,trace_diagonal,Complex.re_sum,Complex.ofReal_re]
  let B := star U.val * A * U.val
  have hn : ‖B‖ = ‖A‖ := by
    unfold B
    rw [CStarRing.norm_mul_mem_unitary _ U.prop,
      CStarRing.norm_mem_unitary_mul _ (unitary.star_mem U.prop)]
  have he : (A * ρ).trace = (B * D).trace := by
    rw [hd,← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [B, Matrix.mul_assoc]
  rw [he,ht,Finset.mul_sum]
  simp only [D,Matrix.trace,diag_apply,mul_diagonal]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have hp : 0 ≤ l i := hρ.eigenvalues_nonneg i
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right
    (((WalshProduct.entry_le_opNorm B i i).trans_eq hn).trans hA) hp

/-- The displayed S7 bound before the telescope over the replaced sites. -/
theorem conditional_tv (M : I → QubitChannel) (ψ : State I)
    (hψ : normSqState ψ = 1) (N : QubitChannel) {ν : ℝ}
    (h : ‖effect0 N - effect0 (M u)‖ ≤ ν) :
    let cost := ∑ z : Record u, ‖((effect0 N - effect0 (M u)) * density u M ψ z).trace‖
    let budget := ν * ∑ z : Record u, (density u M ψ z).trace.re
    tv (hybridNoisyBorn (Function.update M u N) ψ) (hybridNoisyBorn M ψ) = cost ∧
    cost ≤ budget ∧ budget = ν := by
  intro cost budget
  refine ⟨tv_formula u M ψ N,?_,?_⟩
  · unfold budget
    rw [Finset.mul_sum]
    exact sum_le_sum fun z _ => positive_trace_bound (density_positive u M ψ z) h
  · unfold budget
    rw [← Complex.re_sum,total_trace u M ψ hψ,Complex.one_re,mul_one]

end
end Paper.BasisTrace.Conditional
