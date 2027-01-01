import Paper.RouteContourPressure
import Paper.DepthGeometryReady
import Paper.DepthCountPrecision

/-!
# S11. Physical pressure from paired trails and the exact erasure test

The geometric families count the survivors at the original temperature.
The exponential penalty uses the temperature shifted by one fifth of the
logarithm of the scale. We finish with the pressure statement required by
the forward iteration of each stopped record.
-/
set_option autoImplicit false

namespace Paper.RouteContour

open Finset Real DepthCount.Walk DepthProof DepthNumbers DepthGeometry
open FinalLayer (Point grid)
open ContourShape (Slice)
open ContourShape.Corners (physical_lengths)
open ContourPressure (SlicePressure box_area numerical code_of_temperature)

noncomputable section

variable {V : Box} {I : Finset Incidence} {a : Bool → ℕ}
  {ℓ c : ℕ} {x : ℝ}

theorem survivor_exact (h : Slice ℓ V I a) (hx : 1 ≤ x) (hℓ : 1320 ≤ ℓ)
    (hV : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000*x^2) (m : Fin 4) (hc : Scheduled c) :
    let W := active V I a
    log 2 + (∑ C ∈ survivors W m (theta c), exp (-(theta c + shift x) * C.card)) ≤
      pressureCost c + 35/100 * I.card * ℓ := by
  obtain ⟨hj,hp⟩ := physical_lengths h hV
  have hp' : (ContourShape.perimeter (active V I a) : ℝ) ≤
      (4*487872000 + I.card*(ℓ:ℝ))*x^2 := by
    rw [add_mul]
    exact hp.trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx)))
  have hj' : ((ContourShape.turns (active V I a)).card : ℝ) ≤ 4 + 4*I.card := by
    exact_mod_cast hj
  have hs := (counts h m (code_ge hc)).weighted hc hx (box_area hV) hp' hj'
    (by norm_num) (by positivity) (by positivity)
  have ht := mul_le_mul_of_nonneg_left
    (ContourPressure.boundary_cost hc (by exact_mod_cast hℓ : (1320:ℝ) ≤ ℓ)
      (numerical c hc).1) (Nat.cast_nonneg (α := ℝ) I.card)
  unfold pressureCost
  unfold theta at hs ⊢
  linarith only [hs,ht]

theorem survivor_pressure (h : Slice ℓ V I a) (hx : 1 ≤ x) (hℓ : 1320 ≤ ℓ)
    (hV : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000*x^2) (m : Fin 4) (hc : Scheduled c) :
    let W := active V I a
    log 2 + (∑ C ∈ survivors W m (theta c), exp (-(theta c + shift x) * C.card)) ≤
      (pressure ((c : ℚ)/1000) : ℝ) + 35/100 * I.card * ℓ :=
  (survivor_exact h hx hℓ hV m hc).trans (add_le_add (numerical c hc).2 le_rfl)

/-- The logarithmic inequality before any numerical rounding of Q. -/
theorem log_pressure (h : Slice ℓ V I a) (hx : 1 ≤ x) (hℓ : 1320 ≤ ℓ)
    (hV : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000*x^2) (m : Fin 4) (hc : Scheduled c)
    {α : Finset Point → ℝ}
    (ha : ∀ S ∈ (active V I a).powerset, 0 ≤ α S)
    (hal : ∀ S ∈ (active V I a).powerset, 0 < α S → Aligned (active V I a) S m)
    (hp : ∀ Y ∈ (active V I a).powerset,
      (∑ S ∈ (active V I a).powerset, α S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1) :
    let W := active V I a
    log (∑ S ∈ W.powerset, α S * exp (-(theta c + shift x) * disagreements W S)) ≤
      pressureCost c + 35/100 * I.card * ℓ := by
  intro W
  apply le_trans _ (survivor_exact h hx hℓ hV m hc)
  have hn : 0 ≤ ∑ S ∈ W.powerset,
      α S * exp (-(theta c + shift x) * disagreements W S) :=
    sum_nonneg fun S hs => mul_nonneg (ha S hs) (exp_pos _).le
  rcases hn.eq_or_lt with hz|hpos
  · rw [← hz,log_zero]
    exact add_nonneg (Real.log_nonneg (by norm_num)) (sum_nonneg fun _ _ => (exp_pos _).le)
  · exact (log_le_iff_le_exp hpos).mpr
      (pressure_exp h (le_add_of_nonneg_right (shift_nonneg hx)) ha hal hp)

theorem active_pressure (h : Slice ℓ V I a) (hx : 1 ≤ x) (hℓ : 1320 ≤ ℓ)
    (hV : ∀ b, ((V.axis b).card : ℝ) ≤ 487872000*x^2) (m : Fin 4) :
    SlicePressure (active V I a) m x I.card ℓ := by
  intro α ha hal hp t ht
  obtain ⟨c,hc,rfl⟩ := code_of_temperature ht
  have he : (((c : ℚ)/1000 : ℚ) : ℝ) = theta c := by unfold theta; push_cast; rfl
  rw [he]
  have hs : theta c ≤ theta c + shift x := le_add_of_nonneg_right (shift_nonneg hx)
  exact (pressure_exp h hs ha hal hp).trans (exp_le_exp.mpr (survivor_pressure h hx hℓ hV m hc))

/-- This instantiates the same slice and matching used as the pressure
input of the physical one-record proof. -/
theorem record_pressure {σ : ℕ → Fin 4} {L N K d : ℕ} {P : Partition L (N*K) ℓ}
    {v : Point} {A : Finset ℕ} {Z : Finset Point} {ξ : Record}
    (hσ : Cyclic σ) (hd : 550 ≤ d) (hℓ : ℓ = (12*d+4)/5) (hK : K = 140*ℓ)
    (hv : v ∈ grid N) (hξ : ξ ∈ ShellJoint.records P d v A Z) (t : ℕ) :
    SlicePressure (active (region P v ξ.j) ξ.I (remaining σ d (t+1))) (σ t)
      (scale d) ξ.I.card ℓ := by
  obtain ⟨_,hj,hI⟩ := record_facts (by omega) (by omega) hv hξ
  intro α
  exact active_pressure (contour_slice hσ hd (by omega) (by omega) hv hI (t+1))
    (scale_ge hd) (by omega) (region_upper P hd hℓ hK hv hj) (σ t)

end
end Paper.RouteContour
