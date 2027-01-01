import Paper.ContourPressureSchedule
import Paper.ContourSplitPressure
import Paper.ContourShapeConnected
import Paper.DepthCountPressure

/-!
# The physical pressure inequality from a five-class counting bound

The contour splitting theorem accounts for the reduced-purity inequality.
The numerical comparison is with the exact walk counts in the catalogue
bound. The only shape estimates needed after counting are elementary
consequences of the two side lengths of the uncut box.
-/

set_option autoImplicit false
namespace Paper.ContourPressure
open Finset Real Paper.DepthProof Paper.DepthCount.Walk Paper.DepthNumbers
open FinalLayer (Point island side)
open Paper.DepthGeometry (Box Incidence active active_subset)
open Paper.ContourSplit (catalogue)

noncomputable section

variable {W : Finset Point} {m : Fin 4} {x B ℓ : ℝ} {A P J : ℕ}

theorem numerical : Numerical := pressure_bounds

theorem pressure_of_counts (hx : 1 ≤ x) (hB : 0 ≤ B) (hℓ : 1320 ≤ ℓ)
    (hA : (A:ℝ) ≤ 487872000^2*x^4)
    (hP : (P:ℝ) ≤ 4*487872000*x^2 + B*ℓ) (hJ : (J:ℝ) ≤ 4+4*B)
    (hw : island side W)
    (hcount : ∀ c : ℕ, 867 ≤ c → Counts card (catalogue W m (theta c)) c A P J) :
    SlicePressure W m x B ℓ :=
  pressure_exp_of numerical hcount
    (fun hθ hθ' ha hal hp => ContourSplit.pressure_exp hw hθ hθ' ha hal hp)
    hx hB hℓ hA hP hJ

variable {V : Box} {I : Finset Incidence} {a : Bool → ℕ}

theorem box_area (hV : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000*x^2) :
    (V.sites.card : ℝ) ≤ 487872000^2*x^4 := by
  rw [Box.card_sites, Nat.cast_mul]
  exact (mul_le_mul (hV true) (hV false) (by positivity) (by positivity)).trans_eq (by ring)

theorem active_area (hV : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000*x^2) :
    ((active V I a).card : ℝ) ≤ 487872000^2*x^4 :=
  (Nat.cast_le.mpr (card_le_card (active_subset V I a))).trans (box_area hV)

theorem perimeter {n : ℕ} (hV : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000*x^2) :
    ((2*((V.axis true).card+(V.axis false).card) + I.card*n : ℕ) : ℝ) ≤
      4*487872000*x^2 + I.card*(n:ℝ) := by
  push_cast
  linarith only [hV true, hV false]

/-- In this estimate the number of omitted boundary incidences is counted
directly. There is no subtraction for adjacent intervals. -/
theorem active_of_counts {n : ℕ}
    (h : ContourShape.Slice n V I a) (hx : 1 ≤ x) (hn : 1320 ≤ n)
    (hV : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000*x^2)
    (hcount : ∀ c : ℕ, 867 ≤ c →
      Counts card (catalogue (active V I a) m (theta c)) c V.sites.card
        (2*((V.axis true).card+(V.axis false).card) + I.card*n : ℕ) (4+4*I.card : ℕ)) :
    SlicePressure (active V I a) m x I.card n :=
  pressure_of_counts hx (by positivity) (by exact_mod_cast hn)
    (box_area hV) (perimeter hV) (by push_cast; exact le_rfl) h.island hcount

/-- The logarithmic statement of the slice pressure bound. Lean's real
logarithm is zero at zero. The exponential form also gives this case
because the upper bound is nonnegative. -/
theorem SlicePressure.log_bound (h : SlicePressure W m x B ℓ)
    (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) {a : Finset Point → ℝ}
    (ha : ∀ S ∈ W.powerset, 0 ≤ a S)
    (hal : ∀ S ∈ W.powerset, 0 < a S → DepthGeometry.Aligned W S m)
    (hp : ∀ Y ∈ W.powerset, (∑ S ∈ W.powerset, a S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1)
    (θ : ℚ) (ht : θ ∈ temperatures) :
    log (∑ S ∈ W.powerset,
      a S * exp (-((θ:ℝ)+shift x) * DepthGeometry.disagreements W S)) ≤
        (pressure θ : ℝ) + 35/100 * B * ℓ := by
  have hn : 0 ≤ ∑ S ∈ W.powerset,
      a S * exp (-((θ:ℝ)+shift x) * DepthGeometry.disagreements W S) :=
    sum_nonneg fun S hs => mul_nonneg (ha S hs) (exp_pos _).le
  rcases hn.eq_or_lt with hz | hpos
  · rw [← hz, log_zero]
    exact add_nonneg (pressure_pos θ).le (by positivity)
  · exact (log_le_iff_le_exp hpos).mpr (h ha hal hp θ ht)

end
end Paper.ContourPressure
