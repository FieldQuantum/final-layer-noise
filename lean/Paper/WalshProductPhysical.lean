import Paper.WalshProductQubits
import Paper.WalshProductEstimator

/-!
# Walsh example on a physical register

An arbitrary bijection pairs the actual sites into two equally large
halves. The very same observable has a linear Boolean evaluation on a
measurement record and an exponential lower bound for representation
by sums of local tensor products, in any product measurement basis.
-/

set_option autoImplicit false
namespace Paper.WalshProduct

open Finset Matrix FinalLayer Paper.Circuit
open scoped Matrix.L2OpNorm Kronecker
noncomputable section

variable {I : Type} {m : ℕ} (e : Fin m ⊕ Fin m ≃ I)

/-- The physical wiring pairs sites e(inl i), e(inr i). -/
def paired (x : I → Bool) : List (Bool × Bool) :=
  pairs (fun i => x (e (.inl i))) (fun i => x (e (.inr i)))

def physicalValue (x : I → Bool) : ℝ :=
  value (fun i => x (e (.inl i))) (fun i => x (e (.inr i)))

theorem physical_evaluate (x : I → Bool) :
    Executes (paired e x) (parity (paired e x)) (2*m) ∧
    (if parity (paired e x) then (-1:ℝ) else 1) = physicalValue e x :=
  evaluate _ _

theorem physical_value_bound (x : I → Bool) : |physicalValue e x| ≤ 1 :=
  (abs_value _ _).le

def join (x y : Bits m) (i : I) : Bool := Sum.elim x y (e.symm i)

@[simp] theorem join_left (x y : Bits m) (i : Fin m) :
    join e x y (e (.inl i)) = x i := by simp [join]

@[simp] theorem join_right (x y : Bits m) (i : Fin m) :
    join e x y (e (.inr i)) = y i := by simp [join]

theorem physical_join (x y : Bits m) : physicalValue e (join e x y) = value x y := by
  simp [physicalValue]

variable [Fintype I] [DecidableEq I]

def halfDiag (u : Fin m → I) (A : I → Mat Qubit) (x : Bits m) : ℂ :=
  ∏ i, A (u i) (boolToQubit (x i)) (boolToQubit (x i))

omit [DecidableEq I] in
theorem tensor_join (A : I → Mat Qubit) (x y : Bits m) :
    let z := configBoolEquiv I (join e x y)
    BasisTrace.tensor A z z =
      halfDiag (fun i => e (.inl i)) A x * halfDiag (fun i => e (.inr i)) A y := by
  intro z
  rw [BasisTrace.tensor,of_apply,← Equiv.prod_comp e,Fintype.prod_sum_type]
  simp [z,configBoolEquiv,halfDiag]

def rotateFactors (V : I → Gate Qubit) (A : I → Mat Qubit) (i : I) : Mat Qubit :=
  (V i).val * A i * star (V i).val

theorem measurement_error {J : Type} [Fintype J] (V : I → Gate Qubit)
    (f : (I → Bool) → ℝ) (A : J → I → Mat Qubit) :
    ‖BasisTrace.observable V f - ∑ j, BasisTrace.tensor (A j)‖ =
    ‖diagonal (fun a => (f ((configBoolEquiv I).symm a) : ℂ)) -
      ∑ j, BasisTrace.tensor (rotateFactors V (A j))‖ := by
  let R := BasisTrace.rotation V
  let D := diagonal (fun a => (f ((configBoolEquiv I).symm a) : ℂ))
  have hu : R ∈ unitary (Mat (Config I)) := BasisTrace.rotation_unitary V
  have he : R * (star R * D * R) * star R = D := by
    have hh := unitary.mul_star_self_of_mem hu
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hh, Matrix.one_mul,
      Matrix.mul_assoc, hh, Matrix.mul_one]
  change ‖star R * D * R - _‖ = _
  rw [← CStarRing.norm_mem_unitary_mul _ hu, ← CStarRing.norm_mul_mem_unitary _
    (unitary.star_mem hu), Matrix.mul_sub, Matrix.sub_mul, he,
    Matrix.mul_sum, Matrix.sum_mul]
  simp only [R,BasisTrace.rotation,BasisTrace.tensor_star,BasisTrace.tensor_mul]
  rfl

/-- Every term is an arbitrary (possibly nondiagonal) tensor of 2m
one-qubit matrices. The operator error is measured on the full register. -/
theorem physical_product_lower {J : Type} [Fintype J] (V : I → Gate Qubit)
    (A : J → I → Mat Qubit) {η : ℝ}
    (h : ‖BasisTrace.observable V (physicalValue e) - ∑ j, BasisTrace.tensor (A j)‖ ≤ η) :
    (1 - η^2) * (2^m : ℝ) ≤ Fintype.card J := by
  rw [measurement_error] at h
  let B := fun j => rotateFactors V (A j)
  let L : Matrix (Bits m) J ℂ := of fun x j => halfDiag (fun i => e (.inl i)) (B j) x
  let R : Matrix J (Bits m) ℂ := of fun j y => halfDiag (fun i => e (.inr i)) (B j) y
  refine (rank_lower (L*R) ?_).trans (Nat.cast_le.mpr
    ((rank_mul_le_left L R).trans (rank_le_card_width L)))
  intro x y
  have he := (entry_le_opNorm _ (configBoolEquiv I (join e x y))
    (configBoolEquiv I (join e x y))).trans h
  simp only [Matrix.sub_apply,diagonal_apply_eq,Equiv.symm_apply_apply,physical_join,
    Matrix.sum_apply,tensor_join] at he
  simpa only [L,R,Matrix.mul_apply,of_apply,H,B] using he

open Real MeasureTheory Paper.AdaptiveWindow Paper.SpecialUnitary
open Paper.FinitePrecision

/-- The estimator executes the exact sign circuit on every sample. The
target is the same observable as in `physical_product_lower`. -/
theorem physical_estimator :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L m : ℕ) (e : Fin m ⊕ Fin m ≃ Site L) (V : Site L → Gate Qubit) (γ ε : ℝ),
        2 ≤ L → ∀ (h0 : 0 ≤ γ) (h1 : γ ≤ 1), 0 < ε → ε ≤ 1 →
        let n := L*L
        let w := window L ((K/3) * log (↑n / (ε/6)))
        let b := coinBits n (ε/6)
        let μ := productHaar (CircuitIndex L d)
        let err := fun A : SpecialGates L d =>
          traceMAE (BasisTrace.observable V (physicalValue e)) (depolarized h0 h1 A)
            (ProductBasis.law γ w b (ProductBasis.rotate V (embed A)))
            (fun x => if parity (paired e x) then -1 else 1) ⌈36/ε^2⌉₊
        K * log (↑n / ε) ≤ ↑n * γ → Integrable err μ ∧ (∫ A, err A ∂μ) ≤ ε := by
  obtain ⟨d₀,hd₀,H⟩ := trace_estimator
  refine ⟨d₀,hd₀,fun d hd => ?_⟩
  obtain ⟨K,hK,Hd⟩ := H d hd
  refine ⟨K,hK,?_⟩
  intro L m e V γ ε hL h0 h1 hε hε' n w b μ err hz
  refine Hd L V γ ε (physicalValue e) (fun x => if parity (paired e x) then -1 else 1)
    hL h0 h1 hε hε' (physical_value_bound e) ?_ hz
  intro x
  dsimp only
  rw [(physical_evaluate e x).2,sub_self,abs_zero]
  positivity

end
end Paper.WalshProduct
