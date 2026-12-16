import FinalLayer.ManySwap

/-! Contraction on a joint, possibly entangled input. The two copies
are swapped on the selected subset of active sites. A diagonal sign
from idle sites may be included in the reduced matrix. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory Matrix
open scoped Kronecker ComplexConjugate
noncomputable section


variable {V : Type} [DecidableEq V] [Fintype V]
abbrev TwoStrings (V : Type) := Config V × Config V

def form (A : Mat (Config V)) (p : Word V) : ℂ :=
  ∑ x, ∑ y, A x y * stringEntry p x y

def tensorEntry (A : Mat (Config V)) (u v : TwoStrings V) : ℂ :=
  A u.1 v.1 * A u.2 v.2

theorem squared_form (A : Mat (Config V)) (p : Word V) :
    form A p ^ 2 = ∑ u : TwoStrings V, ∑ v : TwoStrings V, tensorEntry A u v *
      (stringEntry p u.1 v.1 * stringEntry p u.2 v.2) := by
  rw [form,sq,Finset.sum_mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro z _
  rw [Finset.sum_mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro w _
  exact mul_mul_mul_comm _ _ _ _

theorem swap_evaluation (A : Mat (Config V)) (S : Finset V) :
    (∑ p, (swapCoeff S p : ℂ) * form A p ^ 2) =
      ∑ u, tensorEntry A u (exchangeSites S u) := by
  simp_rw [squared_form,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  have he (v : TwoStrings V) :
      (∑ p, (swapCoeff S p : ℂ) * (tensorEntry A u v *
        (stringEntry p u.1 v.1 * stringEntry p u.2 v.2))) =
        if v = exchangeSites S u then tensorEntry A u v else 0 := by
    simp_rw [mul_left_comm (↑(swapCoeff S _) : ℂ) (tensorEntry A u v)]
    rw [← Finset.mul_sum,swap_entries,mul_ite,mul_one,mul_zero]
  simp_rw [he]
  simp

theorem perm_contraction {X : Type} [Fintype X] (e : Equiv.Perm X)
    (f : X → ℝ) (hn : ∑ x, f x ^ 2 = 1) :
    ∑ x, f x * f (e x) ≤ 1 := by
  have hs := sum_le_sum (s := univ) (fun x _ =>
    show 2 * (f x * f (e x)) ≤ (f x)^2 + (f (e x))^2 by nlinarith [sq_nonneg (f x - f (e x))])
  have hcopy : (∑ x, f (e x)^2) = ∑ x, f x^2 := Equiv.sum_comp e (fun x => (f x)^2)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,hcopy,hn] at hs
  linarith

theorem swap_contract (A : Mat (Config V)) (S : Finset V)
    (f : Config V → ℝ) (hn : ∑ x, (f x)^2 = 1)
    (he : ∀ x y, ‖A x y‖ ≤ f x * f y) :
    ‖∑ p, (swapCoeff S p : ℂ) * form A p ^ 2‖ ≤ 1 := by
  let g (u : TwoStrings V) := f u.1 * f u.2
  have hg : ∑ u, (g u)^2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [g,mul_pow,← Finset.mul_sum,hn,mul_one]
  rw [swap_evaluation]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (perm_contraction (exchangeSites S) g hg)
  apply sum_le_sum
  intro u _
  let v := exchangeSites S u
  change ‖A u.1 v.1 * A u.2 v.2‖ ≤ (f u.1 * f u.2) * (f v.1 * f v.2)
  rw [norm_mul,mul_mul_mul_comm (f u.1)]
  exact mul_le_mul (he _ _) (he _ _) (norm_nonneg _) ((norm_nonneg _).trans (he _ _))

theorem swap_expectation (A : Mat (Config V)) (S : Finset V)
    (f : Config V → ℝ) (hn : ∑ x, (f x)^2 = 1)
    (he : ∀ x y, ‖A x y‖ ≤ f x * f y) (v : Word V → ℝ)
    (hv : ∀ p, 0 < swapCoeff S p → form A p = (v p : ℂ)) :
    ∑ p, swapCoeff S p * (v p)^2 ≤ 1 := by
  have eq : ((∑ p, swapCoeff S p * (v p)^2 : ℝ) : ℂ) =
      ∑ p, (swapCoeff S p : ℂ) * form A p ^ 2 := by
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro p _
    have hp : 0 ≤ swapCoeff S p := by unfold swapCoeff; split <;> positivity
    rcases hp.eq_or_lt with hz | hpos
    · simp [← hz]
    rw [Complex.ofReal_mul,Complex.ofReal_pow,hv _ hpos]
  have hs := swap_contract A S f hn he
  rw [← eq,Complex.norm_real,Real.norm_eq_abs] at hs
  exact (le_abs_self _).trans hs

end
end FinalLayer
