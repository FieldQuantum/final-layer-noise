import Paper.WalshProductPhysical
import FinalLayer.Walsh

/-!
# Spin parity and pair parity as physical observables

The paired phase is the product of actual two-qubit controlled Z
gates on the specified wires. Either member of a pair can be flipped.
The operator approximation bound specializes to error 1/2 here.
-/

set_option autoImplicit false
namespace Paper.WalshProduct
open Finset Matrix FinalLayer Paper.Circuit
open scoped Matrix.L2OpNorm
noncomputable section
variable {I : Type} {m : ℕ}

def czPhase (u : EdgeSpace) : ℂ := if u.1 = 1 ∧ u.2 = 1 then -1 else 1

def cz : Gate EdgeSpace :=
  ⟨diagonal czPhase, by
    have hs : star (diagonal czPhase) = diagonal czPhase := by
      ext i j
      simp [Matrix.star_apply, diagonal_apply, czPhase, eq_comm]
      split_ifs <;> simp_all
    have hh : diagonal czPhase * diagonal czPhase = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      refine congrArg diagonal ?_
      funext u
      unfold czPhase
      split <;> simp
    rw [unitary.mem_iff, hs, hh]
    trivial⟩

def spinValue [Fintype I] (x : I → Bool) : ℝ := (-1:ℝ)^(∑ i, (x i).toNat)

section Operators
variable [Fintype I] [DecidableEq I]

private theorem computational (f : (I → Bool) → ℝ) :
    BasisTrace.observable (fun _ => 1) f =
      diagonal fun a => (f ((configBoolEquiv I).symm a) : ℂ) := by
  have hr : BasisTrace.rotation (fun _ : I => 1) = 1 := BasisTrace.tensor_one
  rw [BasisTrace.observable,hr,star_one,Matrix.one_mul,Matrix.mul_one]

theorem spin_observable :
    BasisTrace.observable (fun _ : I => 1) spinValue =
      BasisTrace.tensor (fun _ => pauli 3) := by
  have hz : pauli 3 = diagonal fun q => (-1:ℂ) ^ (qubitToBool q).toNat := by
    change !![(1 : ℂ),0;0,-1] = diagonal _
    ext i j
    fin_cases i <;> fin_cases j
    · rw [diagonal_apply_eq]
      change (1:ℂ) = (-1)^0
      exact (pow_zero _).symm
    · rw [diagonal_apply_ne _ (by decide)]
      rfl
    · rw [diagonal_apply_ne _ (by decide)]
      rfl
    · rw [diagonal_apply_eq]
      change (-1:ℂ) = (-1)^1
      exact (pow_one _).symm
  rw [computational,hz,tensor_diagonal]
  simp only [spinValue, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    prod_pow_eq_pow_sum]
  rfl

def localCZ (a b : I) : Mat (Config I) :=
  diagonal fun x => czPhase (x a,x b)

theorem localCZ_action (a b : I) (ψ : State I) :
    localCZ a b *ᵥ ψ = applyGate (a,b) cz ψ := by
  funext x
  rw [localCZ,mulVec_diagonal, applyGate, sum_eq_single (x a,x b)]
  · simp [cz]
  · intro y _ hy
    simp [cz,diagonal_apply,Ne.symm hy]
  · exact fun h => (h (mem_univ _)).elim

private theorem ordered_product (a b : Fin m → I) :
    (List.ofFn fun i => localCZ (a i) (b i)).prod =
      diagonal fun x => ∏ i, czPhase (x (a i),x (b i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.prod_cons, ih (fun i => a i.succ) (fun i => b i.succ)]
    simp only [localCZ,diagonal_mul_diagonal,Fin.prod_univ_succ]

def productCZ (e : Fin m ⊕ Fin m ≃ I) : Mat (Config I) :=
  (List.ofFn fun i => localCZ (e (.inl i)) (e (.inr i))).prod

theorem cz_observable (e : Fin m ⊕ Fin m ≃ I) :
    BasisTrace.observable (fun _ => 1) (physicalValue e) = productCZ e := by
  rw [computational,productCZ,ordered_product (fun i => e (.inl i)) (fun i => e (.inr i))]
  refine congrArg diagonal ?_
  funext x
  simp only [physicalValue,value,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,
    ← prod_pow_eq_pow_sum, Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  have hq (q : Qubit) : (q == 1) = decide (q = 1) := by fin_cases q <;> rfl
  by_cases hl : x (e (.inl i)) = 1 <;> by_cases hr : x (e (.inr i)) = 1 <;>
    simp [configBoolEquiv,qubitToBool,czPhase,hq,hl,hr]


theorem productCZ_action (e : Fin m ⊕ Fin m ≃ I) (ψ : State I) :
    productCZ e *ᵥ ψ =
      applyGateList (List.ofFn fun i => (e (.inl i),e (.inr i),cz)) ψ := by
  have ht (n : ℕ) (a b : Fin n → I) (φ : State I) :
      applyGateList (List.ofFn fun i => (a i,b i,cz)) φ =
        (List.ofFn fun i => localCZ (a i) (b i)).prod *ᵥ φ := by
    induction n generalizing φ with
    | zero => simp [applyGateList]
    | succ n ih =>
      rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons]
      change applyGateList _ (applyGate (a 0,b 0) cz φ) = _
      rw [ih (fun i => a i.succ) (fun i => b i.succ),←localCZ_action,
        ordered_product (fun i => a i.succ) (fun i => b i.succ)]
      funext x
      rw [localCZ,diagonal_mul_diagonal,mulVec_diagonal,mulVec_diagonal,mulVec_diagonal]
      ring
  exact (ht m (fun i => e (.inl i)) (fun i => e (.inr i)) ψ).symm

theorem controlled_lower (e : Fin m ⊕ Fin m ≃ I) {J : Type} [Fintype J]
    (A : J → I → Mat Qubit)
    (h : ‖productCZ e - ∑ j, BasisTrace.tensor (A j)‖ ≤ 1/2) :
    3/4 * (2^m : ℝ) ≤ Fintype.card J := by
  rw [← cz_observable] at h
  have hh := physical_product_lower e (fun _ => 1) A h
  norm_num at hh ⊢
  exact hh

theorem no_tensor (e : Fin m ⊕ Fin m ≃ I) (hm : 0 < m) (A : I → Mat Qubit) :
    1/2 < ‖productCZ e - BasisTrace.tensor A‖ := by
  by_contra! h
  have h' := controlled_lower e (J := Unit) (fun _ => A) (by simpa using h)
  have hp : (2:ℝ)^1 ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
  norm_num at h' hp
  linarith

end Operators

theorem value_flip_left (a b : Bits m) (i : Fin m) :
    value (invertBit a i) b = if b i then -value a b else value a b := by
  let s := (univ : Finset (Fin m)).erase i
  have hs : (∑ j ∈ s, (invertBit a i j).toNat * (b j).toNat) =
      ∑ j ∈ s, (a j).toNat * (b j).toNat := by
    refine sum_congr rfl fun j hj => ?_
    rw [invertBit, Function.update_of_ne (mem_erase.mp hj).1]
  have he (v : Bits m) : value v b =
      (-1:ℝ)^((v i).toNat * (b i).toNat) *
        (-1:ℝ)^(∑ j ∈ s, (v j).toNat * (b j).toNat) := by
    rw [value,←pow_add,add_sum_erase _ (fun j => (v j).toNat * (b j).toNat) (mem_univ i)]
  rw [he,he a,hs,invertBit,Function.update_self]
  cases a i <;> cases b i <;> simp

theorem value_flip_right (a b : Bits m) (i : Fin m) :
    value a (invertBit b i) = if a i then -value a b else value a b := by
  have hc (u v : Bits m) : value u v = value v u := by simp [value,Nat.mul_comm]
  rw [hc a, hc a, value_flip_left]

variable [DecidableEq I] (e : Fin m ⊕ Fin m ≃ I) (x : I → Bool) (i : Fin m)

theorem flip_left :
    physicalValue e (invertBit x (e (.inl i))) =
      if x (e (.inr i)) then -physicalValue e x else physicalValue e x := by
  simpa [physicalValue, value, invertBit, Function.update_apply, e.injective.eq_iff] using
    value_flip_left (fun j => x (e (.inl j))) (fun j => x (e (.inr j))) i

theorem flip_right :
    physicalValue e (invertBit x (e (.inr i))) =
      if x (e (.inl i)) then -physicalValue e x else physicalValue e x := by
  simpa [physicalValue, value, invertBit, Function.update_apply, e.injective.eq_iff] using
    value_flip_right (fun j => x (e (.inl j))) (fun j => x (e (.inr j))) i

theorem flip_iff :
    (physicalValue e (invertBit x (e (.inl i))) = -physicalValue e x ↔ x (e (.inr i))) ∧
    (physicalValue e (invertBit x (e (.inr i))) = -physicalValue e x ↔ x (e (.inl i))) := by
  have h : physicalValue e x ≠ -physicalValue e x := by
    intro h
    have ha : |physicalValue e x| = 1 := abs_value _ _
    rw [show physicalValue e x = 0 by linarith] at ha
    norm_num at ha
  rw [flip_left,flip_right]
  constructor <;> split <;> simp_all

end
end Paper.WalshProduct
