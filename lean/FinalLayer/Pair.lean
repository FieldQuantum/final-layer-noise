import FinalLayer.Exchange
import FinalLayer.Revelation
import FinalLayer.Product

/-! End of the two-point argument. The combinatorial estimates of the
two families and their intersection are inputs to this file. -/
set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def cover (G H : Finset I → ℝ) (V : Finset I) := G V + H V - G V * H V

theorem signed_cover (m : Finset I → ℝ) (i j : I) (G H : Finset I → ℝ) :
    signedSum m i j (cover G H) =
    signedSum m i j G + signedSum m i j H - signedSum m i j (fun V => G V * H V) := by
  unfold signedSum
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  unfold cover
  ring

theorem root_triangle (a b : ℝ) :
    Real.sqrt |a+b| ≤ Real.sqrt |a| + Real.sqrt |b| := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, (abs_add_le a b).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (abs_nonneg _),Real.sq_sqrt (abs_nonneg _)]
  linarith [show 0 ≤ Real.sqrt |a| * Real.sqrt |b| by positivity]

theorem root_cover (a b c : ℝ) :
    Real.sqrt |a+b-c| ≤ Real.sqrt |a| + Real.sqrt |b| + Real.sqrt |c| := by
  rw [sub_eq_add_neg]
  apply (root_triangle _ _).trans
  rw [abs_neg]
  exact add_le_add (root_triangle _ _) le_rfl

/-- The exponential bound may be large near the endpoints. Use the
unit covariance bound there, and linearize exp(t)-1 only when t ≤ 1. -/
theorem two_regimes {x y z w e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hy' : y ≤ 1) (hu : e ≤ 1) (he : e ≤ 4*(z+w+z*w))
    (hg : z ≤ exp (2*x)-1) (hh : w ≤ y) :
    e ≤ 16*exp 1 * (x+y) := by
  have h₁ : 1 ≤ exp 1 := one_le_exp_iff.mpr (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right h₁ hy
  by_cases h : 2*x ≤ 1
  · have hlow := add_one_le_exp (-(2*x))
    have hi := mul_le_mul_of_nonneg_left hlow (exp_pos (2*x)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at hi
    have he' := mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) hx
    have hz' : z ≤ 2*exp 1*x := by linarith
    have hw := mul_le_mul_of_nonneg_left (hh.trans hy') hz
    linarith
  · linarith [mul_le_mul_of_nonneg_right h₁ hx]

variable {Ω : Type*} [MeasurableSpace Ω]

def rootCost (m : Ω → Finset I → ℝ) (i j : I) (g : Finset I → ℝ) (u : Ω) :=
  Real.sqrt |signedSum (m u) i j g|

/-- S4 from the signed estimates S35 and the size estimates S36 and S37.
Here Ω carries both the random gates and the uniform conditioning record.
The four Walsh evaluations of the density are four times the table entries. -/
theorem pair_of_cost {ν : Measure Ω} {m : Ω → Finset I → ℝ} (i j : I)
    {a b c d : Ω → ℝ} (hp : ∀ u, 0 ≤ a u ∧ 0 ≤ b u ∧ 0 ≤ c u ∧ 0 ≤ d u)
    (hw : ∀ u, (∑ S, m u S) = 4*a u ∧ (∑ S, m u S * walshSign j S) = 4*b u ∧
      (∑ S, m u S * walshSign i S) = 4*c u ∧
      (∑ S, m u S * walshSign i S * walshSign j S) = 4*d u)
    (G H : Finset I → ℝ) (C : Finset I → Finset I)
    (hcut : ∀ u V, cover G H V ≠ 1 →
      i ∉ C V ∧ (j ∈ V → j ∈ C V) ∧ ∀ S ⊆ V, Splits (m u) (C V) S)
    (hg : Integrable (rootCost m i j G) ν) (hh : Integrable (rootCost m i j H) ν)
    (hk : Integrable (rootCost m i j (fun V => G V * H V)) ν)
    {z w : ℝ} (hz : 0 ≤ z)
    (hG : (∫ u, rootCost m i j G u ∂ν) ≤ 8*z)
    (hH : (∫ u, rootCost m i j H u ∂ν) ≤ 8*w)
    (hK : (∫ u, rootCost m i j (fun V => G V * H V) u ∂ν) ≤ 8*z*w)
    {N R s : ℕ} {β : ℝ} (hβ : 0 < β)
    (hlarge : z ≤ exp (2*((N:ℝ)^2 * exp (-β*R))) - 1)
    (hsmall : w ≤ exp (-β*s)) {e : ℝ} (hu : e ≤ 1)
    (hd : e = ∫ u, 4 * |det4 (a u) (b u) (c u) (d u)| /
      mass (a u) (b u) (c u) (d u) ∂ν) :
    e ≤ 16 * exp 1 * ((N:ℝ)^2 * exp (-β*R) + exp (-β*s)) := by
  apply two_regimes (by positivity) (by positivity) hz
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
    hu _ hlarge hsmall
  let K := fun V => G V * H V
  let f := fun u => (rootCost m i j G u + rootCost m i j H u + rootCost m i j K u)/2
  have hi : Integrable f ν := ((hg.add hh).add hk).div_const _
  have hi' : (∫ u, f u ∂ν) ≤ 4 * (z + w + z*w) := by
    have hab : Integrable (fun u => rootCost m i j G u + rootCost m i j H u) ν := hg.add hh
    unfold f K
    rw [integral_div,integral_add hab hk,integral_add hg hh]
    linarith
  apply le_trans _ hi'
  rw [hd]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall ?_) hi
    (Filter.Eventually.of_forall ?_)
  · intro u
    obtain ⟨ha,hb,hc,hd'⟩ := hp u
    unfold mass
    positivity
  · intro u
    obtain ⟨ha,hb,hc,hd'⟩ := hp u
    obtain ⟨wa,wb,wc,wd⟩ := hw u
    have hdet : signedSum (m u) i j (cover G H) = 16*det4 (a u) (b u) (c u) (d u) := by
      rw [component_exchange _ _ _ _ C (hcut u),walsh_determinant,wa,wb,wc,wd]
      unfold det4
      ring
    apply (remove_denominator ha hb hc hd').trans
    rw [← hdet,signed_cover]
    exact div_le_div_of_nonneg_right (root_cover _ _ _) (by norm_num)

end
end FinalLayer
