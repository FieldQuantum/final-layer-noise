import Paper.ReleaseReference
import Paper.WalshProduct

/-!
# Exact regression inputs for the active and full-replacement paths

A gate occurrence may be the identity or X ⊗ X. Both are in SU(4).
Masks have rate zero or one. This provides instances of the actual
signed-table interface, without assuming correct input conversion.
-/
set_option autoImplicit false
namespace Paper.ReleaseExamples
open FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.ReleaseEncoding (Tables Codes Sound Accurate encode decode roundtrip integers)
open Paper.SpecialUnitary (embed SU4)
open Paper.RouteCostModel (digits Call exactValue)
open Paper.ChannelsConcrete (pauliXGate)
open scoped Kronecker
variable {σ : ℕ → Fin 4} {L d : ℕ}

noncomputable def both : SU4 :=
  ⟨⟨pauliXGate.val ⊗ₖ pauliXGate.val,
    WalshProduct.tensor_unitary pauliXGate.property pauliXGate.property⟩,by
    change (pauliXGate.val ⊗ₖ pauliXGate.val).det = 1
    rw [Matrix.det_kronecker]
    norm_num [Qubit,pauliXGate,pauli,Matrix.det_fin_two]⟩

noncomputable def gates (flip : Index σ L d → Bool) : Ensemble σ L d :=
  fun k => if flip k then both else 1

def entry (f : Bool) (a b : EdgeSpace) : Bool :=
  if f then decide (a.1 ≠ b.1 ∧ a.2 ≠ b.2) else decide (a = b)

def flag (flip : Index σ L d → Bool) (full : Bool) : Call σ L d → Bool
  | none => full
  | some ((k,a,b),im) => !im && entry (flip k) a b

def rate (full : Bool) : ℝ := if full then 1 else 0

theorem component (flip : Index σ L d → Bool) (full : Bool) (i : Call σ L d) :
    exactValue (embed (gates flip)) (rate full) i = if flag flip full i then 1 else 0 := by
  rcases i with (_ | ⟨⟨k,a,b⟩,t⟩)
  · rfl
  · have h : (embed (gates flip) k).val a b = if entry (flip k) a b then 1 else 0 := by
      by_cases hf : flip k = true
      · simp only [embed,gates,hf,if_true]
        change (pauliXGate.val ⊗ₖ pauliXGate.val) a b = _
        rcases a with ⟨a₁,a₂⟩
        rcases b with ⟨b₁,b₂⟩
        fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
          norm_num [entry,pauliXGate,pauli,Matrix.kroneckerMap_apply]
      · simp only [embed,gates,hf,if_false]
        change (1 : Mat EdgeSpace) a b = _
        simp [Matrix.one_apply,entry,hf]
    cases t <;> cases e : entry (flip k) a b <;> simp [exactValue,h,flag,e]

def code (p : ℕ) (v : Bool) : ReleaseEncoding.Signed p :=
  (false,⟨if v then (1:ℕ) <<< p else 0,by
    split
    · rw [Nat.shiftLeft_eq,one_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    · positivity⟩)

theorem encoded (p : ℕ) (v : Bool) :
    code p v = encode p (if v then (2:ℤ)^p else 0) := by
  have h : (2:ℕ)^p < 2^(p+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : (0:ℤ) ≤ 2^p := by positivity
  cases v <;> simp [code,encode,Nat.shiftLeft_eq,Int.natAbs_pow,Nat.mod_eq_of_lt h,not_lt.mpr hp]

theorem code_eq (p : ℕ) (v : Bool) :
    (decode (code p v) : ℝ) / 2^p = if v then 1 else 0 := by
  have h : (if v then (2:ℤ)^p else 0).natAbs < 2^(p+2) := by
    cases v
    · simp
    · simp only [if_true,Int.natAbs_pow]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [encoded,roundtrip h]
  cases v <;> simp

def words (flip : Index σ L d → Bool) (full : Bool) (M : ℕ) : Codes σ L d M :=
  fun i => code (digits M i + 1) (flag flip full i)

theorem accurate (flip : Index σ L d → Bool) (full : Bool) (M : ℕ) :
    Accurate (gates flip) (rate full) (words flip full M) := by
  intro i
  simp only [component,integers,words,code_eq,sub_self,abs_zero]
  positivity

def tables (flip : Index σ L d → Bool) (full : Bool) (M : ℕ) : Tables σ L d M :=
  (words flip full M,words flip full 4)

theorem sound (flip : Index σ L d → Bool) (full : Bool) (M : ℕ) :
    Sound (gates flip) (rate full) (tables flip full M) :=
  ⟨accurate flip full M,accurate flip full 4⟩

theorem draw (flip : Index σ L d → Bool) (full : Bool)
    (T j K A : ℕ) (p : ReleaseUniform.Plan) (s : UniformAccuracy.FullTape L p.M) :
    let y := tables flip full p.M
    ReleaseReference.draw T j K A p y s = (ReleaseEncoding.sample T j K A p y s).1 := by
  have h : 0 ≤ rate full ∧ rate full ≤ 1 := by cases full <;> simp [rate]
  exact (ReleaseReference.draw_eq _ _ _ _ _ _ h.1 h.2 (sound flip full p.M)).symm

end Paper.ReleaseExamples
