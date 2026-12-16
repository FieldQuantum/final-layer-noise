import FinalLayer.JointPair

/-! The two copies are functions of the same random gates. Weighted AM-GM applied before integration avoids any independence assumption. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

def EndBound (ν : Measure Ω) (g : Ω → ℝ) (a : ℝ) :=
  Integrable g ν ∧ (∫ u, |g u| ∂ν) ≤ 4 * exp a

theorem root_product {A B : ℝ} (a b : ℝ) :
    Real.sqrt |A*B| ≤ (exp ((b-a)/2) * |A| + exp ((a-b)/2) * |B|)/2 := by
  let x := exp ((b-a)/2)*|A|
  let y := exp ((a-b)/2)*|B|
  have he : x*y = |A*B| := by
    unfold x y
    rw [mul_mul_mul_comm,← exp_add,show (b-a)/2 + (a-b)/2 = 0 by ring,exp_zero,one_mul,abs_mul]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  change _ ≤ ((x+y)/2)^2
  nlinarith [sq_nonneg (x-y)]

def envelope (a b : ℝ) (p q : Ω → ℝ) (u : Ω) :=
  (exp ((b-a)/2) * |p u| + exp ((a-b)/2) * |q u|)/2

theorem envelope_mean {a b : ℝ} {p q : Ω → ℝ} (hp : EndBound ν p a) (hq : EndBound ν q b) :
    Integrable (envelope a b p q) ν ∧
    (∫ u, envelope a b p q u ∂ν) ≤ 4*exp ((a+b)/2) := by
  have h₁ := hp.1.abs.const_mul (exp ((b-a)/2))
  have h₂ := hq.1.abs.const_mul (exp ((a-b)/2))
  refine ⟨(h₁.add h₂).div_const _,?_⟩
  unfold envelope
  rw [integral_div,integral_add h₁ h₂,integral_const_mul,integral_const_mul]
  apply (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hp.2 (exp_pos _).le)
    (mul_le_mul_of_nonneg_left hq.2 (exp_pos _).le)) (by norm_num : (0:ℝ)≤2)).trans
  rw [mul_left_comm _ (4:ℝ),mul_left_comm (exp _) (4:ℝ),← exp_add,← exp_add,
    show (b-a)/2+a = (a+b)/2 by ring,show (a-b)/2+b = (a+b)/2 by ring]
  exact le_of_eq (by ring)

def patternCost (p q r s : Ω → ℝ) (u : Ω) := Real.sqrt |p u * s u - q u * r u|

theorem pattern_cost {a b : ℝ} {p q r s : Ω → ℝ}
    (hp : EndBound ν p a) (hq : EndBound ν q a)
    (hr : EndBound ν r b) (hs : EndBound ν s b) :
    Integrable (patternCost p q r s) ν ∧
    (∫ u, patternCost p q r s u ∂ν) ≤ 8*exp ((a+b)/2) := by
  obtain ⟨hi,h₁⟩ := envelope_mean hp hs
  obtain ⟨hj,h₂⟩ := envelope_mean hq hr
  have he : ∀ u, patternCost p q r s u ≤ envelope a b p s u + envelope a b q r u := by
    intro u
    unfold patternCost
    rw [sub_eq_add_neg]
    apply (root_triangle _ _).trans
    rw [abs_neg]
    exact add_le_add (root_product a b) (root_product a b)
  have hm : AEStronglyMeasurable (patternCost p q r s) ν := by
    have ha := (hp.1.aestronglyMeasurable.mul hs.1.aestronglyMeasurable).sub
      (hq.1.aestronglyMeasurable.mul hr.1.aestronglyMeasurable)
    exact Real.continuous_sqrt.comp_aestronglyMeasurable (continuous_abs.comp_aestronglyMeasurable ha)
  have hu : Integrable (patternCost p q r s) ν :=
    (hi.add hj).mono' hm (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,patternCost,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact he u)
  refine ⟨hu,?_⟩
  have hh : Integrable (fun u => envelope a b p s u + envelope a b q r u) ν := hi.add hj
  apply (integral_mono hu hh he).trans
  rw [integral_add hi hj]
  linarith

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : Type*} [DecidableEq X]

def restrictTo (F : Finset I → Finset X) (T : Finset X) (c : Finset I → ℝ) (U : Finset I) :=
  if F U = T then c U else 0

def value (m : Ω → Finset I → ℝ) (F : Finset I → Finset X) (T : Finset X)
    (s : Finset I → ℝ) (u : Ω) :=
  ∑ U, restrictTo F T (m u) U * s U

def subdet (m : Ω → Finset I → ℝ) (i j : I) (F : Finset I → Finset X)
    (t : Finset X × Finset X) (u : Ω) :=
  value m F t.1 (fun _ => 1) u * value m F t.2 (fun S => walshSign i S * walshSign j S) u -
  value m F t.1 (walshSign j) u * value m F t.2 (walshSign i) u

omit [MeasurableSpace Ω] in
theorem subdet_formula (m : Ω → Finset I → ℝ) (i j : I) (F : Finset I → Finset X)
    (t : Finset X × Finset X) (u : Ω) :
    subdet m i j F t u =
      ∑ p : SupportPair I, if (F p.1,F p.2) = t then kernel (m u) i j p else 0 := by
  obtain ⟨A,B⟩ := t
  unfold subdet value
  rw [Fintype.sum_prod_type,sum_mul,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  by_cases ha : F S = A <;> by_cases hb : F T = B <;>
    simp [kernel,restrictTo,ha,hb]
  ring

omit [MeasurableSpace Ω] in
theorem grouped_det (m : Ω → Finset I → ℝ) (i j : I) (F : Finset I → Finset X)
    (g : Finset I → ℝ) (T : Finset (Finset X × Finset X))
    (he : ∀ A B, g (A ∪ B) = if (F A,F B) ∈ T then 1 else 0) (u : Ω) :
    signedSum (m u) i j g = ∑ t ∈ T, subdet m i j F t u := by
  unfold signedSum
  simp_rw [subdet_formula]
  rw [sum_comm (s := T)]
  apply sum_congr rfl
  intro p _
  rw [occupied, he, sum_ite_eq]
  split <;> simp

end
end FinalLayer
