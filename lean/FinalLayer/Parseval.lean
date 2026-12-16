import FinalLayer.LocalPair

/-! Walsh norm estimates for uniformly randomized bits, including
conditional laws with a nonuniform exterior. The flip must preserve
the underlying probability law and reverse just the prescribed signs. -/

set_option autoImplicit false
namespace FinalLayer
open Finset Real MeasureTheory
noncomputable section


variable {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {ν : Measure Ω} {m : Ω → Finset I → ℝ}

structure FlipLaw (ν : Measure Ω) (m : Ω → Finset I → ℝ) : Prop where
  bounded : ∀ S, Statistic (fun u => m u S)
  flip : ∀ i : I, ∃ T, MeasurePreserving T ν ν ∧
    ∀ u S, m (T u) S = m u S * walshSign i S

def scaleCoeff (m : Ω → Finset I → ℝ) (a : Finset I → ℝ) (u : Ω) (S : Finset I) :=
  m u S * a S

theorem flip_scaled (h : FlipLaw ν m) (a : Finset I → ℝ) : FlipLaw ν (scaleCoeff m a) := by
  refine ⟨fun S => stat_mul (h.bounded S) (stat_const (a S)),?_⟩
  intro i
  obtain ⟨T,ht,hh⟩ := h.flip i
  refine ⟨T,ht,fun u S => ?_⟩
  rw [scaleCoeff,scaleCoeff,hh,mul_right_comm]

theorem flip_off_diagonal (h : FlipLaw ν m) {S R : Finset I} (hne : S ≠ R) :
    (∫ u, m u S * m u R ∂ν) = 0 := by
  have hd : ∃ i, ¬(i ∈ S ↔ i ∈ R) := by
    by_contra! he
    exact hne (Finset.ext he)
  obtain ⟨i,hi⟩ := hd
  obtain ⟨T,ht,hT⟩ := h.flip i
  have hs : walshSign i S * walshSign i R = -1 := by
    by_cases hS : i ∈ S <;> by_cases hR : i ∈ R <;> simp_all [walshSign]
  have he (u : Ω) : m (T u) S * m (T u) R = -(m u S * m u R) := by
    rw [hT,hT,mul_mul_mul_comm,hs,mul_neg_one]
  have hh := map_mean ht (stat_mul (h.bounded S) (h.bounded R)).meas
  simp_rw [he] at hh
  rw [integral_neg] at hh
  linarith

variable [Fintype I]

def series (m : Ω → Finset I → ℝ) (u : Ω) := ∑ S, m u S

def avgNorm (ν : Measure Ω) (m : Ω → Finset I → ℝ) := ∫ u, |series m u| ∂ν

theorem flip_stat (h : FlipLaw ν m) : Statistic (series m) := stat_sum h.bounded

theorem series_sq_stat (h : FlipLaw ν m) : Statistic (fun u => series m u ^ 2) := by
  simp_rw [sq]
  exact stat_mul (flip_stat h) (flip_stat h)

theorem flip_parseval [IsProbabilityMeasure ν] (h : FlipLaw ν m) :
    (∫ u, series m u ^ 2 ∂ν) = ∑ S, ∫ u, (m u S)^2 ∂ν := by
  have hi (S : Finset I) : Integrable (fun u => m u S * series m u) ν :=
    stat_int (stat_mul (h.bounded S) (flip_stat h))
  have he (u : Ω) : series m u ^ 2 = ∑ S, m u S * series m u := by
    rw [sq,← Finset.sum_mul]
    rfl
  simp_rw [he]
  rw [integral_finset_sum _ (fun S _ => hi S)]
  apply sum_congr rfl
  intro S _
  have ht (R : Finset I) : Integrable (fun u => m u S * m u R) ν :=
    stat_int (stat_mul (h.bounded S) (h.bounded R))
  simp only [series,Finset.mul_sum]
  rw [integral_finset_sum _ (fun R _ => ht R),sum_eq_single S]
  · simp only [sq]
  · exact fun R _ hn => flip_off_diagonal h hn.symm
  · simp

theorem sign_norm (h : FlipLaw ν m) (i : I) :
    avgNorm ν (scaleCoeff m (walshSign i)) = avgNorm ν m := by
  obtain ⟨T,ht,hT⟩ := h.flip i
  have hh : (fun u => series m (T u)) = series (scaleCoeff m (walshSign i)) := by
    funext u
    simp only [series,hT,scaleCoeff]
  have he := map_mean ht (meas_abs (flip_stat h).meas)
  simp_rw [show ∀ u, series m (T u) = series (scaleCoeff m (walshSign i)) u from congrFun hh] at he
  exact he

end
end FinalLayer
