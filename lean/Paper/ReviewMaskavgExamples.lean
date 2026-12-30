import Paper.ReviewMaskavgTrace
import Paper.ReviewMaskavgAxes

/-!
# S4. Signed operators and the correlated two-axis example
-/
set_option autoImplicit false

namespace Paper.ReviewMaskavg
open Finset Real MeasureTheory FinalLayer
noncomputable section


open Paper.Circuit Paper.BasisTrace Paper.Sampler

/-- A bilinear term disappears already under the first of two projections.
This notation groups the matrix rows with the second direction. -/
theorem bilinear {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (A : AxisLaw μ) (a : ℝ) (b c : Fin 3 → ℝ) (D : Fin 3 → Fin 3 → ℝ) :
    let f := fun x : Cube 2 α => a + dot3 b (A.dir (x 0)) + dot3 c (A.dir (x 1)) +
      dot3 (fun k => dot3 (D k) (A.dir (x 1))) (A.dir (x 0))
    midpoint A f 0 = (fun x => a + dot3 c (A.dir (x 1))) ∧
    midpoint A (midpoint A f 0) 1 = (fun _ => a) := by
  intro f
  have h : midpoint A f 0 = (fun x => a + dot3 c (A.dir (x 1))) := by
    funext x
    simp [f, FinalLayer.midpoint, flipAt,A.antipodal]
    ring
  rw [h]
  refine ⟨rfl,?_⟩
  funext x
  simp [FinalLayer.midpoint,flipAt,A.antipodal]
  ring

def correlated : State Bool := fun q =>
  if q false = q true then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

def twoOutcomes : Bool × Bool ≃ (Bool → Bool) where
  toFun p b := if b then p.2 else p.1
  invFun z := (z false,z true)
  left_inv _ := rfl
  right_inv z := by funext b; cases b <;> rfl

theorem correlated_born (z : Bool → Bool) :
    bornProb correlated z = if z false = z true then 1/2 else 0 := by
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  cases hf : z false <;> cases ht : z true <;>
    simp [bornProb,correlated,configBoolEquiv,hf,ht,boolToQubit,inv_pow,h,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg,Real.sqrt_nonneg,one_div]

theorem correlated_normalized (z : Bool → Bool) :
    (∑ x, bornProb correlated x) = 1 ∧ condSpinOn (bornProb correlated) ∅ false z = 0 := by
  have h : (∑ x, bornProb correlated x) = 1 := by
    rw [← Equiv.sum_comp twoOutcomes,Fintype.sum_prod_type]
    norm_num [twoOutcomes,Fintype.sum_bool,correlated_born]
  have hf : (∑ x ∈ univ.filter (fun x : Bool → Bool => x false = false),
      bornProb correlated x) = 1/2 := by
    rw [sum_filter,← Equiv.sum_comp twoOutcomes,Fintype.sum_prod_type]
    norm_num [twoOutcomes,Fintype.sum_bool,correlated_born]
  refine ⟨h,?_⟩
  have he : univ.filter (agreeOn ∅ z) = univ := by ext; simp [agreeOn]
  norm_num [condSpinOn,condFalseOn,marginalOn,he,agreeOn,h,hf]

abbrev rightQubit : Finset Bool := {true}
def leftTarget : Outside rightQubit := ⟨false,by simp [rightQubit]⟩
def rightSite : ↥rightQubit := ⟨true,by simp [rightQubit]⟩

def rightConfig : Qubit ≃ Config (↥rightQubit) where
  toFun q _ := q
  invFun y := y rightSite
  left_inv _ := rfl
  right_inv y := by
    funext j
    change y rightSite = y j
    exact congrArg y (Subtype.ext (mem_singleton.mp j.2).symm)

def leftConfig : Bool ≃ (Outside rightQubit → Bool) where
  toFun b _ := b
  invFun y := y leftTarget
  left_inv _ := rfl
  right_inv y := by
    funext j
    change y leftTarget = y j
    have hj := j.2
    exact congrArg y (Subtype.ext (by simpa [leftTarget,rightQubit] using hj))



def correlatedOperator :=
  signedDensity rightQubit correlated univ leftTarget 0

theorem correlated_entry (q r : Qubit) :
    correlatedOperator (rightConfig q) (rightConfig r) =
      if q = r then (if q = 0 then (1:ℂ)/2 else -(1:ℂ)/2) else 0 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hh : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1/2 := by
    rw [← sq,inv_pow,h,one_div]
  rw [correlatedOperator,signed_expansion,← Equiv.sum_comp leftConfig]
  fin_cases q <;> fin_cases r <;>
    norm_num [Fintype.sum_bool, Matrix.sum_apply, Matrix.smul_apply, pureDensity,conditional,
      correlated,join,configBoolEquiv, boolToQubit, rightConfig,leftConfig,leftTarget,rightQubit,
      signBit,Complex.star_def,hh]

def basisVector (q : Qubit) : Config (↥rightQubit) → ℂ :=
  fun y => if y = rightConfig q then 1 else 0

/-- The signed operator has both a positive and a negative eigenvalue
even with a normalized state and an empty conditioning record. -/
theorem indefinite :
    (∑ x, bornProb correlated x) = 1 ∧
    (∀ z, condSpinOn (bornProb correlated) ∅ false z = 0) ∧
    (∀ q, basisVector q ≠ 0) ∧
    correlatedOperator.mulVec (basisVector 0) = ((1:ℂ)/2) • basisVector 0 ∧
    correlatedOperator.mulVec (basisVector 1) = (-(1:ℂ)/2) • basisVector 1 := by
  have hm (q : Qubit) :
      correlatedOperator.mulVec (basisVector q) =
        (if q = 0 then (1:ℂ)/2 else -(1:ℂ)/2) • basisVector q := by
    funext x
    obtain ⟨p,rfl⟩ := rightConfig.surjective x
    simp [Matrix.mulVec,dotProduct,basisVector,correlated_entry]
    by_cases hp : p = q <;> simp [hp]
  refine ⟨(correlated_normalized (fun _ => false)).1,fun z => (correlated_normalized z).2,
    ?_,by simpa using hm 0,by simpa using hm 1⟩
  exact fun q h => by simpa [basisVector] using congrFun h (rightConfig q)


end
end Paper.ReviewMaskavg
