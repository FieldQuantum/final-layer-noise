import Paper.ContourPressureWeighted
import Paper.ContourPressureSlice

/-!
# From the contour formula to all scheduled temperatures

We pass through a natural temperature code for the finite walk counts.
The split estimate already uses the shifted exponent, while removability
in the catalogue is tested at the unshifted temperature.
-/

set_option autoImplicit false

namespace Paper.ContourPressure
open Finset Real Paper.DepthProof Paper.DepthCount.Walk Paper.DepthNumbers
open FinalLayer (Point)
open Paper.DepthGeometry (Aligned disagreements)
open Paper.ContourSplit (catalogue)

noncomputable section

theorem code_of_temperature {θ : ℚ} (ht : θ ∈ temperatures) :
    ∃ c : ℕ, Scheduled c ∧ (c : ℚ)/1000 = θ := by
  have he : temperatures = [867,954,1040,1127,1214,1300].map
      (fun c : ℕ => (c : ℚ)/1000) := by norm_num [temperatures]
  rw [he] at ht
  exact List.mem_map.mp ht

/-- Both numerical inequalities of S11, using the exact finite walk counts. -/
def Numerical : Prop :=
  ∀ c : ℕ, Scheduled c →
    c1 c + 4*c2 c/1320 < 310741/1000000 ∧
    log 2 + 487872000^2 * c0 c + 4*487872000*c1 c + 4*c2 c ≤
      (pressure ((c : ℚ)/1000) : ℝ)

variable {W : Finset Point} {m : Fin 4} {x B ℓ : ℝ} {A P J : ℕ}

/-- The physical counting and splitting statements give the hypothesis
of the interpolated forward step at every temperature in the schedule. -/
theorem pressure_exp_of (hnum : Numerical)
    (hcount : ∀ c : ℕ, 867 ≤ c → Counts card (catalogue W m (theta c)) c A P J)
    (hsplit : ∀ {θ θ' : ℝ} {a : Finset Point → ℝ},
      0 ≤ θ → θ ≤ θ' →
      (∀ S ∈ W.powerset, 0 ≤ a S) →
      (∀ S ∈ W.powerset, 0 < a S → Aligned W S m) →
      (∀ Y ∈ W.powerset, (∑ S ∈ W.powerset, a S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1) →
      (∑ S ∈ W.powerset, a S * exp (-θ' * disagreements W S)) ≤
        exp (log 2 + ∑ C ∈ catalogue W m θ, exp (-θ' * C.card)))
    (hx : 1 ≤ x) (hB : 0 ≤ B) (hℓ : 1320 ≤ ℓ)
    (hA : (A:ℝ) ≤ 487872000^2*x^4)
    (hP : (P:ℝ) ≤ 4*487872000*x^2 + B*ℓ) (hJ : (J:ℝ) ≤ 4+4*B) :
    SlicePressure W m x B ℓ := by
  intro a ha hal hp θ ht
  obtain ⟨c, hc, rfl⟩ := code_of_temperature ht
  have hθ : (((c : ℚ)/1000 : ℚ) : ℝ) = theta c := by unfold theta; push_cast; rfl
  rw [hθ]
  have hθ₀ : 0 ≤ theta c := by unfold theta; positivity
  have hd : theta c ≤ theta c + shift x := le_add_of_nonneg_right (shift_nonneg hx)
  refine (hsplit hθ₀ hd ha hal hp).trans (exp_le_exp.mpr ?_)
  have h := hcount c (code_ge hc)
  exact h.pressure_bound hc hx hB hℓ hA hP hJ (hnum c hc).1 (hnum c hc).2

end
end Paper.ContourPressure
