import Paper.ReviewSlideLocal

/-!
# Uniform local suppression when the artificial boundary is negligible
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

open Paper.SpecialUnitary Filter Asymptotics

variable {L d K : ℕ}

theorem no_boundary (hd : threshold ≤ d) (hK : 1 ≤ K) (hs : 9*K^2 ≤ d)
    (hN : 1 ≤ Paper.ReviewSlide.count L d K)
    (B : Box L d K) (hb : B.b = 0)
    (M : Finset (Site L)) (W : Site L → Gate Qubit) :
    (∫ S, boxL1 B M (measurement standard L d W S) ∂productHaar (Index standard L d)) ≤
      exp 250000 * exp (-(1/23040:ℝ) * d * B.k) := by
  rw [← exp_add]
  refine (local_suppression hd hK hs hN B M W).trans ?_
  apply exp_le_exp.mpr
  rw [hb]
  push_cast
  linarith

theorem small_boundary (B : Box L d K)
    (hd : 23040000000 ≤ d)
    (hb : (B.b:ℝ)*log d ≤ (1/11520000000:ℝ)*B.k) :
    boxCost B ≤ exp (-(1/92160:ℝ)*d*B.k) := by
  have h₀ : (23040000000:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (1:ℝ) ≤ B.k := by exact_mod_cast (show 1 ≤ B.k from B.positive)
  have h₂ := mul_le_mul h₀ h₁ (by norm_num) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ d from Nat.cast_nonneg _)
  apply exp_le_exp.mpr
  linarith

theorem boundary_decay {l t w : ℕ → ℕ} (B : ∀ n, Box (l n) (t n) (w n))
    (ht : Tendsto t atTop atTop)
    (hb : (fun n => ((B n).b:ℝ) * log (t n)) =o[atTop] (fun n => ((B n).k:ℝ))) :
    ∀ᶠ n in atTop, boxCost (B n) ≤ exp (-(1/92160:ℝ)*t n*(B n).k) := by
  filter_upwards [ht.eventually (eventually_ge_atTop 23040000000),
    hb.bound (by norm_num : (0:ℝ) < 1/11520000000)] with n hd h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (B n).k : (0:ℝ) ≤ (B n).k)] at h
  exact small_boundary (B n) hd ((le_abs_self _).trans h)

theorem physical_boundary_decay {l t w : ℕ → ℕ} (B : ∀ n, Box (l n) (t n) (w n))
    (ht : Tendsto t atTop atTop)
    (hb : (fun n => ((B n).b:ℝ) * log (t n)) =o[atTop] (fun n => ((B n).k:ℝ)))
    (hw : ∀ᶠ n in atTop, 1 ≤ w n ∧ 9*(w n)^2 ≤ t n ∧
      1 ≤ Paper.ReviewSlide.count (l n) (t n) (w n)) :
    ∀ᶠ n in atTop, ∀ (M : Finset (Site (l n))) (W : Site (l n) → Gate Qubit),
      (∫ S, boxL1 (B n) M (measurement standard (l n) (t n) W S)
        ∂productHaar (Index standard (l n) (t n))) ≤
        exp (-(1/92160:ℝ)*t n*(B n).k) := by
  filter_upwards [ht.eventually (eventually_ge_atTop threshold),hw,boundary_decay B ht hb]
    with n hd h hdecay M W
  exact (local_suppression hd h.1 h.2.1 h.2.2 (B n) M W).trans hdecay

end
end Paper.ReviewSlide
