import Paper.ReleaseExamples
import Paper.EmpiricalGeneratorLocal

/-!
# Signed superposition inputs at half replacement probability

Use the actual Hadamard from the Clifford model. Its tensor square is
special unitary and has dyadic entries ±1/2. Pairs of occurrences can
therefore test destructive interference using exact signed inputs. The
decoder and the reference sampler are related to the charged program
for every tape and every choice of the active gate occurrences.
-/
set_option autoImplicit false
namespace Paper.ReleaseInterference
open FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.ReleaseEncoding (Tables Codes Sound Accurate encode decode roundtrip integers)
open Paper.SpecialUnitary (embed SU4)
open Paper.RouteCostModel (digits Call exactValue)
open Paper.Empirical.Binary.Generator (H)
open scoped Kronecker
variable {σ : ℕ → Fin 4} {L d : ℕ}

private noncomputable def r : ℂ := (Real.sqrt (1/2) : ℝ)

private theorem square : r*r = 1/2 := by
  unfold r
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

def sign (x y : Qubit) := decide (x = 1 ∧ y = 1)

private theorem H_entry (x y : Qubit) :
    H.val x y = if sign x y then -r else r := by
  change (Real.sqrt (1/2) • (pauli 1 + pauli 3)) x y = _
  rw [show pauli 3 = !![(1:ℂ),0;0,-1] from rfl]
  fin_cases x <;> fin_cases y <;>
    norm_num [sign,pauli,Matrix.smul_apply,Complex.real_smul,r]

theorem determinant : H.val.det = -1 := by
  rw [Matrix.det_fin_two]
  simp only [H_entry]
  change r * -r - r*r = -1
  rw [mul_neg,square]
  norm_num

noncomputable def pair : SU4 :=
  ⟨⟨H.val ⊗ₖ H.val,WalshProduct.tensor_unitary H.property H.property⟩,by
    change (H.val ⊗ₖ H.val).det = 1
    rw [Matrix.det_kronecker,determinant]
    norm_num [Qubit]⟩

def negative (a b : EdgeSpace) := xor (sign a.1 b.1) (sign a.2 b.2)

theorem pair_entry (a b : EdgeSpace) :
    pair.val.val a b = if negative a b then -(1:ℂ)/2 else 1/2 := by
  change H.val a.1 b.1 * H.val a.2 b.2 = _
  rw [H_entry,H_entry,negative]
  cases sign a.1 b.1 <;> cases sign a.2 b.2 <;> norm_num [square]

noncomputable def gates (active : Index σ L d → Bool) : Ensemble σ L d :=
  fun k => if active k then pair else 1

/-- Twice the required component. The noise coordinate represents 1/2. -/
def twice (active : Index σ L d → Bool) : Call σ L d → ℤ
  | none => 1
  | some ((k,a,b),im) =>
    if im then 0 else if active k then (if negative a b then -1 else 1)
    else if a = b then 2 else 0

theorem component (active : Index σ L d → Bool) (i : Call σ L d) :
    exactValue (embed (gates active)) (1/2) i = (twice active i:ℝ)/2 := by
  rcases i with (_ | ⟨⟨k,a,b⟩,im⟩)
  · norm_num [exactValue,twice]
  · by_cases h : active k = true
    · have he : (embed (gates active) k).val a b =
          if negative a b then -(1:ℂ)/2 else 1/2 := by
        simp only [embed,gates,h,if_true]
        exact pair_entry a b
      cases im <;> cases hs : negative a b <;> norm_num [exactValue,twice,h,he,hs]
    · have he : (embed (gates active) k).val a b = if a = b then 1 else 0 := by
        simp only [embed,gates,if_neg h]
        exact Matrix.one_apply
      simp only [exactValue,twice,he,if_neg h]
      cases im <;> by_cases hab : a = b <;> norm_num [hab]

theorem bounded (active : Index σ L d → Bool) (i : Call σ L d) :
    (twice active i).natAbs ≤ 2 := by
  rcases i with (_|⟨⟨k,a,b⟩,im⟩)
  · norm_num [twice]
  · simp only [twice]
    split_ifs <;> decide

def words (active : Index σ L d → Bool) (M : ℕ) : Codes σ L d M :=
  fun i => encode (digits M i + 1) (twice active i * 2^(digits M i))

theorem accurate (active : Index σ L d → Bool) (M : ℕ) :
    Accurate (gates active) (1/2) (words active M) := by
  intro i
  have h : (twice active i * 2^(digits M i)).natAbs < 2^(digits M i + 1 + 2) := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (bounded active i)) ?_
    change 2 * 2^(digits M i) < _
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hf : (integers (words active M) i:ℝ) / 2^(digits M i+1) = twice active i / (2:ℝ) := by
    rw [integers,words,roundtrip h]
    push_cast
    rw [pow_succ]
    field_simp
    exact mul_assoc _ _ _
  simp only [component,hf,sub_self,abs_zero]
  positivity

def tables (active : Index σ L d → Bool) (M : ℕ) : Tables σ L d M :=
  (words active M,words active 4)

theorem sound (active : Index σ L d → Bool) (M : ℕ) :
    Sound (gates active) (1/2) (tables active M) :=
  ⟨accurate active M,accurate active 4⟩

theorem draw (active : Index σ L d → Bool) (T j K A : ℕ)
    (p : ReleaseUniform.Plan) (s : UniformAccuracy.FullTape L p.M) :
    let y := tables active p.M
    ReleaseReference.draw T j K A p y s = (ReleaseEncoding.sample T j K A p y s).1 :=
  (ReleaseReference.draw_eq _ _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (sound active p.M)).symm

end Paper.ReleaseInterference
