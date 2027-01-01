import Paper.EmpiricalFrame
import Paper.LightCone

/-!
# Single-copy Pauli transport for mixed Clifford trajectories

Averaging over Pauli faults requires the signed expectation before squaring.
The gate acts on two wires of the full state, which may be entangled with
all other wires. The exchange of two finite indices proves the Heisenberg
transport identity for this concrete implementation of a local gate.
-/

set_option autoImplicit false
namespace Paper.Empirical.Binary

open Finset FinalLayer Paper.Circuit Paper.CircuitDisintegration Paper.AllToAll Paper.LightCone
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

def act (p : Word V) (ψ : State V) : State V :=
  fun x => ∑ y, stringEntry p x y * ψ y

def moment (ψ : State V) (p : Word V) : ℝ := (innerState ψ (act p ψ)).re

theorem moment_sq (ψ : State V) (p : Word V) :
    moment ψ p ^ 2 = pauliSquare ψ p := by
  have h : innerState ψ (act p ψ) = form (reduced (pure ψ) (fun _ => 1)) p := by
    unfold innerState act form
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [reduced, Matrix.of_apply, Fintype.sum_unique, Paper.AllToAll.pure, Complex.ofReal_one, mul_one]
    ring
  rw [moment, h, pauliSquare]

theorem moment_Z (ψ : State V) (A : Finset V) :
    moment ψ (wordZ A) = walsh (bornProb ψ) A := by
  have h : act (wordZ A) ψ = applyZ A ψ := by
    funext x
    rw [act, sum_eq_single x]
    · have hd (v : V) : pauli (wordZ A v) (x v) (x v) =
          if v ∈ A then ((if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) else 1 := by
        generalize x v = q
        by_cases hv : v ∈ A <;> fin_cases q <;> simp [wordZ,hv,pauli]
      simp only [stringEntry, hd, applyZ]
      rw [prod_ite, filter_mem_eq_inter, univ_inter, prod_const_one, mul_one, Complex.ofReal_prod]
    · intro y _ hy
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
      have hz (j k : Qubit) (hne : k ≠ j) : pauli (wordZ A i) j k = 0 := by
        by_cases ha : i ∈ A <;> fin_cases j <;> fin_cases k <;>
          first | exact (hne rfl).elim | simp [wordZ,ha,pauli]
      exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (hz _ _ hi)) _
    · exact fun h => (h (mem_univ _)).elim
  rw [moment, h, walsh_bornProb_eq_expectZ]

private def getPair (e : V × V) (x : Config V) : EdgeSpace := (x e.1,x e.2)

private def putPair (e : V × V) (x : Config V) (a : EdgeSpace) : Config V :=
  Function.update (Function.update x e.2 a.2) e.1 a.1

omit [Fintype V] in
private theorem get_put {e : V × V} (he : e.1 ≠ e.2) (x : Config V) (a : EdgeSpace) :
    getPair e (putPair e x a) = a := by simp [getPair,putPair,he.symm]

omit [Fintype V] in
private theorem put_get (e : V × V) (x : Config V) (a : EdgeSpace) :
    putPair e (putPair e x a) (getPair e x) = x := by
  funext i
  by_cases h : i = e.1
  · subst i
    simp [putPair, getPair]
  by_cases g : i = e.2
  · subst i
    simp [putPair, getPair, h]
  simp [putPair,h,g]

private def exchange {e : V × V} (he : e.1 ≠ e.2) :
    Equiv.Perm (Config V × EdgeSpace) :=
  let f := fun z : Config V × EdgeSpace => (putPair e z.1 z.2, getPair e z.1)
  have h : Function.Involutive f := fun z => by simp [f,put_get,get_put he]
  ⟨f,f,h,h⟩

private def restEntry (p : Word V) (e : V × V) (x y : Config V) : ℂ :=
  ∏ i ∈ (univ.erase e.1).erase e.2, pauli (p i) (x i) (y i)

private theorem rest_put_left (p : Word V) (e : V × V)
    (x y : Config V) (a : EdgeSpace) :
    restEntry p e (putPair e x a) y = restEntry p e x y := by
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨h₂, hi⟩ := mem_erase.mp hi
  simp [putPair,h₂,(mem_erase.mp hi).1]

private theorem rest_put_right (p : Word V) (e : V × V)
    (x y : Config V) (a : EdgeSpace) :
    restEntry p e x (putPair e y a) = restEntry p e x y := by
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨h₂, hi⟩ := mem_erase.mp hi
  simp [putPair,h₂,(mem_erase.mp hi).1]

private def localAct (p : Word V) (e : V × V) (A : Mat EdgeSpace) (ψ : State V) :
    State V := fun x =>
  ∑ y, restEntry p e x y * A (getPair e x) (getPair e y) * ψ y

private theorem gate_left (p : Word V) {e : V × V} (he : e.1 ≠ e.2)
    (U : Gate EdgeSpace) (A : Mat EdgeSpace) (ψ : State V) :
    applyGate e U (localAct p e A ψ) = localAct p e (U.val * A) ψ := by
  funext x
  change (∑ i, U.val (getPair e x) i * localAct p e A ψ (putPair e x i)) = _
  simp only [localAct, rest_put_left, get_put he, Matrix.mul_apply, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  refine sum_congr rfl fun j _ => ?_
  ring

private theorem gate_right (p : Word V) {e : V × V} (he : e.1 ≠ e.2)
    (U : Gate EdgeSpace) (A : Mat EdgeSpace) (ψ : State V) :
    localAct p e A (applyGate e U ψ) = localAct p e (A * U.val) ψ := by
  funext x
  let f := fun z : Config V × EdgeSpace =>
    restEntry p e x z.1 * A (getPair e x) (getPair e z.1) *
      (U.val (getPair e z.1) z.2 * ψ (putPair e z.1 z.2))
  have h : localAct p e A (applyGate e U ψ) x = ∑ z, f z := by
    rw [Fintype.sum_prod_type]
    simp only [localAct, applyGate, mul_sum, f, putPair, getPair]
  rw [h, ← Equiv.sum_comp (exchange he), Fintype.sum_prod_type]
  simp only [f,exchange,Equiv.coe_fn_mk,rest_put_right,get_put he,put_get,
    localAct, Matrix.mul_apply, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  refine sum_congr rfl fun j _ => ?_
  ring

private theorem local_pauli (p : Word V) {e : V × V} (he : e.1 ≠ e.2)
    (a : PairLabel) (ψ : State V) :
    localAct p e (pauli2 a) ψ = act (writePair p e a) ψ := by
  funext x
  refine sum_congr rfl fun y _ => ?_
  have hy : e.2 ∈ univ.erase e.1 := mem_erase.mpr ⟨he.symm, mem_univ _⟩
  have hr : restEntry (writePair p e a) e x y = restEntry p e x y := by
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨h₂,hi⟩ := mem_erase.mp hi
    simp [writePair,h₂,(mem_erase.mp hi).1]
  unfold stringEntry
  rw [← prod_erase_mul _ _ (mem_univ e.1), ← prod_erase_mul _ _ hy]
  unfold restEntry at hr
  rw [hr]
  simp only [restEntry,getPair,pauli2,Matrix.kronecker_apply,writePair,if_true,if_neg he.symm]
  ring

theorem moment_transport (ψ : State V) {e : V × V} (he : e.1 ≠ e.2)
    {U : Gate EdgeSpace} (p : Word V) {b : PairLabel} {c : ℝ}
    (h : conjugate U (pauli2 (readPair p e)) = c • pauli2 b) :
    moment (applyGate e U ψ) p = c * moment ψ (writePair p e b) := by
  have hp : writePair p e (readPair p e) = p := write_read p p e (fun _ _ => rfl)
  have hact := local_pauli p he (readPair p e) (applyGate e U ψ)
  rw [hp] at hact
  have hc : localAct p e (c • pauli2 b) ψ = fun x => (c : ℂ) * act (writePair p e b) ψ x := by
    rw [← local_pauli p he]
    funext x
    simp only [localAct,Matrix.smul_apply,Complex.real_smul,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  rw [moment, ← hact, gate_right p he, applyGate_adjoint he, gate_left p he]
  change (innerState ψ (localAct p e (star U.val * (pauli2 (readPair p e) * U.val)) ψ)).re = _
  rw [← mul_assoc, ← conjugate, h, hc, moment]
  unfold innerState
  simp only [mul_left_comm (star _) (c : ℂ), ← mul_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end
end Paper.Empirical.Binary
