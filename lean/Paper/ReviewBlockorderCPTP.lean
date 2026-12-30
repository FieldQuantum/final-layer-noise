import Paper.ReviewBlockorderChoi

/-!
# Equivalence of channel presentations

The Kraus formula is completely positive and trace preserving.  Its
computational measurement effect can be recovered entrywise from
matrix-unit responses of the original linear map.  Consequently the
rate, bias and physical output probabilities are intrinsic to the map.
-/

set_option autoImplicit false
namespace Paper.ReviewBlockorder
open Matrix Finset FinalLayer Paper.ChannelsConcrete Paper.Circuit
open scoped Matrix ComplexOrder
noncomputable section

def action (N : QubitChannel) : QMap where
  toFun := applyChannel N
  map_add' X Y := by simp [applyChannel,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c X := by simp [applyChannel,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem action_trace (N : QubitChannel) (X : Mat Qubit) :
    (action N X).trace = X.trace := by
  have h := trace_dual N X 1
  simpa only [adjointChannel,mul_one,N.tp] using h

def withAncilla (n : ℕ) (K : Mat Qubit) : Mat (Fin n × Qubit) :=
  Matrix.of fun a b => if a.1 = b.1 then K a.2 b.2 else 0

theorem ancilla_entry {n : ℕ} (K : Mat Qubit) (X : Mat (Fin n × Qubit))
    (a b : Fin n) (i j : Qubit) :
    (withAncilla n K * X * (withAncilla n K)ᴴ) (a,i) (b,j) =
      (K * Matrix.of (fun u v => X (a,u) (b,v)) * star K) i j := by
  simp [Matrix.mul_apply,Matrix.star_apply,Fintype.sum_prod_type,withAncilla,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ h; simp [Ne.symm h]
  · simp

theorem amplify_action (N : QubitChannel) (n : ℕ) (X : Mat (Fin n × Qubit)) :
    amplify (action N) n X =
      ∑ t, withAncilla n (N.kraus t) * X * (withAncilla n (N.kraus t))ᴴ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [amplify,action,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    applyChannel,Matrix.sum_apply,ancilla_entry]

theorem sum_psd {I J : Type} [Fintype J] (s : Finset I) (A : I → Mat J)
    (h : ∀ i, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact PosSemidef.zero
  | @insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

theorem action_cptp (N : QubitChannel) : CPTP (action N) := by
  refine ⟨action_trace N,fun n X hX => ?_⟩
  rw [amplify_action]
  exact sum_psd _ _ fun _ => hX.mul_mul_conjTranspose_same _

theorem cptp_iff (Φ : QMap) : CPTP Φ ↔ ∃ N : QubitChannel, N.k = 4 ∧ action N = Φ := by
  constructor
  · intro h
    obtain ⟨N,hk,hn⟩ := kraus_of_cptp h
    exact ⟨N,hk,LinearMap.ext hn⟩
  · rintro ⟨N,_,rfl⟩
    exact action_cptp N

/-- The transpose in these indices is required by trace duality. -/
def outputEffect (Φ : QMap) : Mat Qubit :=
  Matrix.of fun i j => Φ (elementary j i) 0 0

theorem action_effect (N : QubitChannel) : outputEffect (action N) = effect0 N := by
  ext i j
  change applyChannel N (elementary j i) 0 0 = adjointChannel N proj0 i j
  simp only [applyChannel,adjointChannel,Matrix.sum_apply,sandwich_elementary]
  refine sum_congr rfl fun t _ => ?_
  simp [Matrix.mul_apply,Matrix.star_apply,proj0,Fin.sum_univ_two,mul_comm]

theorem effect_of_cptp {Φ : QMap} (h : CPTP Φ) :
    ∃ N : QubitChannel, action N = Φ ∧ effect0 N = outputEffect Φ := by
  obtain ⟨N,_,rfl⟩ := (cptp_iff _).mp h
  exact ⟨N,rfl,(action_effect N).symm⟩

theorem intrinsic {N M : QubitChannel} (h : effect0 N = effect0 M) :
    lamHi N = lamHi M ∧ lamLo N = lamLo M ∧ gammaEff N = gammaEff M ∧
    fillBias N = fillBias M ∧ ∀ {I : Type} [Fintype I] [DecidableEq I] (ψ : State I),
      noisyBorn N ψ = noisyBorn M ψ := by
  have eq {A B : Mat Qubit} (ha : A.IsHermitian) (hb : B.IsHermitian) (e : A = B) :
      ha.eigenvalues = hb.eigenvalues := by subst B; rfl
  have he := eq (effect0_isHermitian N) (effect0_isHermitian M) h
  have hh : lamHi N = lamHi M := by rw [lamHi,lamHi,he]
  have hl : lamLo N = lamLo M := by rw [lamLo,lamLo,he]
  have ho : effect1 N = effect1 M := add_left_cancel
    (show effect0 M + effect1 N = effect0 M + effect1 M by
      rw [← h,effect0_add_effect1,h,effect0_add_effect1])
  refine ⟨hh,hl,by rw [gammaEff,gammaEff,hh,hl],by rw [fillBias,fillBias,hh,hl],?_⟩
  intro I _ _ ψ
  funext x
  simp only [noisyBorn,h,ho]

end
end Paper.ReviewBlockorder
