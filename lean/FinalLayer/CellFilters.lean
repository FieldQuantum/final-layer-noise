import FinalLayer.Parseval

/-! Empty-cell projections contract L¹. Occupied-cell projections
cost at most a factor two. The proof is valid with arbitrary extra
random variables and uses only the specified coordinate flips. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


variable {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I] [Fintype I]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {m : Ω → Finset I → ℝ}

def offCell (m : Ω → Finset I → ℝ) (A : Finset I) :=
  scaleCoeff m (fun S => if Disjoint A S then 1 else 0)

def onCell (m : Ω → Finset I → ℝ) (A : Finset I) :=
  scaleCoeff m (fun S => if Disjoint A S then 0 else 1)

omit [MeasurableSpace Ω] in
theorem off_identity (m : Ω → Finset I → ℝ) (i : I) (A : Finset I) (u : Ω) :
    series (offCell m (insert i A)) u =
      (1/2) * (series (offCell m A) u +
        series (scaleCoeff (offCell m A) (walshSign i)) u) := by
  unfold series
  rw [← sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro S _
  by_cases hi : i ∈ S <;> by_cases hA : Disjoint A S <;>
    simp [offCell,scaleCoeff,disjoint_insert_left,hi,hA,walshSign]
  ring

theorem off_contract (h : FlipLaw ν m) (A : Finset I) :
    avgNorm ν (offCell m A) ≤ avgNorm ν m := by
  induction A using Finset.induction_on with
  | empty =>
    have he : offCell m ∅ = m := by funext u S;simp [offCell,scaleCoeff]
    rw [he]
  | @insert i A _ ih =>
    have h₀ : FlipLaw ν (offCell m A) := flip_scaled h _
    have h₁ := flip_scaled h₀ (walshSign i)
    have hi : Integrable (series (offCell m A)) ν := stat_int (flip_stat h₀)
    have hj : Integrable (series (scaleCoeff (offCell m A) (walshSign i))) ν :=
      stat_int (flip_stat h₁)
    have hk : FlipLaw ν (offCell m (insert i A)) := flip_scaled h _
    have hp : Integrable (series (offCell m (insert i A))) ν := stat_int (flip_stat hk)
    apply le_trans _ ih
    unfold avgNorm
    apply le_trans (integral_mono hp.abs ((hi.abs.add hj.abs).const_mul (1/2)) ?_)
    · simp only [Pi.add_apply]
      rw [integral_const_mul,integral_add hi.abs hj.abs]
      have he := sign_norm h₀ i
      unfold avgNorm at he
      rw [he]
      exact le_of_eq (by ring)
    intro u
    dsimp only
    rw [off_identity,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)

theorem on_cost (h : FlipLaw ν m) (A : Finset I) :
    avgNorm ν (onCell m A) ≤ 2 * avgNorm ν m := by
  have h₀ : FlipLaw ν (offCell m A) := flip_scaled h _
  have h₁ : FlipLaw ν (onCell m A) := flip_scaled h _
  have hi := stat_int (ν := ν) (flip_stat h)
  have hj := stat_int (ν := ν) (flip_stat h₀)
  have hk := stat_int (ν := ν) (flip_stat h₁)
  have he (u : Ω) : series (onCell m A) u = series m u - series (offCell m A) u := by
    unfold series
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    by_cases hd : Disjoint A S <;> simp [onCell,offCell,scaleCoeff,hd]
  unfold avgNorm
  apply le_trans (integral_mono hk.abs (hi.abs.add hj.abs) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add hi.abs hj.abs]
    have hd := off_contract h A
    unfold avgNorm at hd
    linarith
  intro u
  dsimp only
  rw [he]
  exact abs_sub _ _

def cellTests (m : Ω → Finset I → ℝ) : List (Finset I × Bool) → Ω → Finset I → ℝ
  | [] => m
  | (A,true) :: xs => onCell (cellTests m xs) A
  | (A,false) :: xs => offCell (cellTests m xs) A

theorem cell_bound (h : FlipLaw ν m) (xs : List (Finset I × Bool)) :
    FlipLaw ν (cellTests m xs) ∧
    avgNorm ν (cellTests m xs) ≤ 2^xs.length * avgNorm ν m := by
  induction xs with
  | nil => simpa [cellTests] using h
  | cons head xs ih =>
    obtain ⟨A,b⟩ := head
    rw [List.length_cons,pow_succ',mul_assoc]
    cases b
    · refine ⟨flip_scaled ih.1 _, (off_contract ih.1 A).trans (ih.2.trans ?_)⟩
      apply le_mul_of_one_le_left _ (by norm_num)
      exact mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)
    exact ⟨flip_scaled ih.1 _, (on_cost ih.1 A).trans
      (mul_le_mul_of_nonneg_left ih.2 (by norm_num))⟩

end
end FinalLayer
