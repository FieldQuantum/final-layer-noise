import Paper.RoutePackingSupport
import Paper.SquareFarProduct

/-!
# Projectors and noisy measurement effects for prescribed strings

The adjoint depolarizing channel sends each computational projector to
a real diagonal effect. Factors outside the observed set are identities.
The expectation of the resulting operator gives the fixed-string marginal.
-/

set_option autoImplicit false

namespace Paper.RoutePacking
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.Sampler
open Paper.CircuitDisintegration (projectState)
open Paper.SquareFar (single depBit depBit_eq depol depolarizing_entry
  noisyBorn_depolarizing marginal_depol marginal_expect marginal_push)
noncomputable section

variable {V : Type} [DecidableEq V] {γ : ℝ}

/-- The effect on a full register obtained by fixing the outcomes on J. -/
def effect (γ : ℝ) (J : Finset V) (z : ↥J → Bool) : State V → State V :=
  test J (fun i b => depBit γ b (pad J z i))

/-- One noisy measurement at i, with prescribed outcome b. -/
def oneEffect (γ : ℝ) (i : V) (b : Bool) : State V → State V :=
  test {i} (fun _ a => depBit γ a b)

theorem one_support (γ : ℝ) (i : V) (b : Bool) : ActsOn {i} (oneEffect γ i b) :=
  test_single i _

theorem one_eq_effect (γ : ℝ) (i : V) (b : Bool) :
    oneEffect γ i b = effect γ {i} (fun _ => b) := by
  funext ψ x
  simp [oneEffect,effect,test,pad]

theorem effect_factor (γ : ℝ) (J : Finset V) (z : ↥J → Bool) (i : ↥J) :
    test {i.val} (fun j a => depBit γ a (pad J z j)) = oneEffect γ i.val (z i) := by
  funext ψ x
  simp [oneEffect,test,pad,i.property]

private theorem bit_iff (a : Qubit) (b : Bool) :
    qubitToBool a = b ↔ a = boolToQubit b := by
  fin_cases a <;> cases b <;> decide

/-- At zero noise the joint effect is literally the computational projector. -/
theorem effect_zero (J : Finset V) (z : ↥J → Bool) :
    effect 0 J z = projectState J z := by
  funext ψ x
  unfold effect test projectState
  rw [← prod_coe_sort]
  by_cases hx : ∀ i : ↥J, x i = boolToQubit (z i)
  · rw [if_pos hx,prod_eq_one,Complex.ofReal_one,one_mul]
    intro i _
    simp [depBit_eq,bit_iff,pad,i.property,hx i]
  · rw [if_neg hx]
    obtain ⟨i,hi⟩ := not_forall.mp hx
    rw [prod_eq_zero (mem_univ i) (by simp [depBit_eq,bit_iff,pad,i.property,hi]),
      Complex.ofReal_zero,zero_mul]

theorem one_zero (i : V) (b : Bool) :
    oneEffect 0 i b = projectState {i} (fun _ => b) := by
  rw [one_eq_effect,effect_zero]

variable [Fintype V]

/-- The matrix entries are the tensor product of actual adjoint-channel
effects on J and identity matrices off J, including both noise endpoints. -/
theorem effect_entries (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (J : Finset V) (z : ↥J → Bool) (ψ : State V) (x : Config V) :
    let N := depolarizingChannel γ h0 h1
    effect γ J z ψ x = ∑ y : Config V,
      (∏ i : V, if i ∈ J then (if pad J z i then effect1 N else effect0 N) (x i) (y i)
        else (1 : Mat Qubit) (x i) (y i)) * ψ y := by
  dsimp only
  simp_rw [depolarizing_entry h0 h1,Matrix.one_apply]
  rw [sum_eq_single x]
  · simp only [if_true,prod_ite_mem,univ_inter,effect,test,Complex.ofReal_prod]
  · intro y _ hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hne)
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),zero_mul]
  · exact fun h => (h (mem_univ _)).elim

/-- Evaluate the operator in any input vector, without a separability
hypothesis on that vector. The equality holds in the complex numbers. -/
theorem effect_expectation (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (J : Finset V) (z : ↥J → Bool) (ψ : State V) :
    innerState ψ (effect γ J z ψ) =
      (marginalDist (noisyBorn (depolarizingChannel γ h0 h1) ψ) J z : ℂ) := by
  rw [noisyBorn_depolarizing,marginal_depol,depol,push,marginal_expect,
    Complex.ofReal_sum,innerState,← Equiv.sum_comp (configBoolEquiv V)]
  apply sum_congr rfl
  intro y _
  let a := configBoolEquiv V y
  have hb (i : V) : qubitToBool (a i) = y i :=
    (bit_iff _ _).mpr rfl
  have hw : (∏ i ∈ J, depBit γ (qubitToBool (a i)) (pad J z i)) =
      ∏ i : ↥J, depBit γ (Paper.Sampler.restrict J y i) (z i) := by
    rw [← prod_coe_sort]
    exact prod_congr rfl fun i _ => by simp [hb,pad,i.property,Paper.Sampler.restrict]
  change star (ψ a) * ((↑(∏ i ∈ J, depBit γ (qubitToBool (a i)) (pad J z i)) : ℂ) *
    ψ a) = (↑(‖ψ a‖^2 * _ : ℝ) : ℂ)
  rw [hw,mul_comm _ (ψ a),← mul_assoc,Complex.star_def,mul_comm (starRingEnd ℂ _),
    Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]

theorem singleton_probability (p : (V → Bool) → ℝ) (i : V) (b : Bool) :
    marginalDist p {i} (fun _ => b) = single p i b := by
  rw [marginal_push,push,single]
  apply sum_congr rfl
  intro y _
  have he : Paper.Sampler.restrict {i} y = (fun _ => b) ↔ y i = b := by
    constructor
    · exact fun h => congrFun h ⟨i,mem_singleton_self _⟩
    · intro h
      funext j
      exact (congrArg y (mem_singleton.mp j.property)).trans h
  simp only [he]

theorem one_expectation (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (i : V) (b : Bool) (ψ : State V) :
    innerState ψ (oneEffect γ i b ψ) =
      (single (noisyBorn (depolarizingChannel γ h0 h1) ψ) i b : ℂ) := by
  rw [one_eq_effect,effect_expectation h0 h1,singleton_probability]

theorem depol_zero (p : (V → Bool) → ℝ) : depol 0 p = p := by
  funext x
  rw [depol,push,sum_eq_single x]
  · simp [depBit_eq]
  · intro y _ hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    rw [prod_eq_zero (mem_univ i) (by simp [depBit_eq,hi]),mul_zero]
  · exact fun h => (h (mem_univ _)).elim

theorem projector_expectation (J : Finset V) (z : ↥J → Bool) (ψ : State V) :
    innerState ψ (projectState J z ψ) = (marginalDist (bornProb ψ) J z : ℂ) := by
  rw [← effect_zero,effect_expectation (le_refl 0) zero_le_one,noisyBorn_depolarizing,depol_zero]

end
end Paper.RoutePacking
