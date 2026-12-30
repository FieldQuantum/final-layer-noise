import Paper.RouteEstimatesLayers

/-!
# SM S9. From a patch run to three-patch circuit scores

With independent patch streams, the per-instance expectation is the
product of the three patch expectations. Sharing the prefix records
across depths still leaves a covariance term in each factor.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional Paper.Empirical.Calibration
noncomputable section

variable {R : Type} [DecidableEq R] [Fintype R] {Y : R → Type} [∀ r, Fintype (Y r)]

theorem product_covariance {p : ∀ r, Y r → ℝ} (sp : ∀ r, ∑ x, p r x = 1)
    (f g : ∀ r, Y r → ℝ) :
    covariance (product p) (product f) (product g) =
      (∏ r, (covariance (p r) (f r) (g r) + mean (p r) (f r) * mean (p r) (g r))) -
        (∏ r, mean (p r) (f r)) * (∏ r, mean (p r) (g r)) := by
  rw [raw_covariance (sum_product sp)]
  unfold product
  simp_rw [← prod_mul_distrib,fun r => raw_covariance (sp r) (f r) (g r),sub_add_cancel]
  rw [independent_product p (fun r y => f r y * g r y),independent_product p f,
    independent_product p g,prod_mul_distrib (f := fun r => mean (p r) (f r))]

/-- Each instance can have a different joint law for the observations
of each patch, including different fault alphabets and shot counts. -/
theorem twenty_sycamore {Ω : Fin 20 → Fin 3 → Type} [∀ i r, Fintype (Ω i r)]
    (p f : ∀ i r, Ω i r → ℝ) (sp : ∀ i r, ∑ y, p i r y = 1)
    (μ : Fin 20 → Fin 3 → ℝ) (hf : ∀ i r, mean (p i r) (f i r) = μ i r) :
    mean (product (fun i => product (p i)))
        (fun x => twenty fun i => ∏ r, f i r (x i r)) =
      twenty (fun i => ∏ r, μ i r) := by
  let w := product (fun i => product (p i))
  have he (i : Fin 20) :
      mean w (fun x => ∏ r, f i r (x i r)) = ∏ r, μ i r := by
    have h := product_coordinate (p := fun i => product (p i))
      (fun i => sum_product (sp i)) i (product (f i))
    exact h.trans ((independent_product (p i) (f i)).trans
      (prod_congr rfl fun r _ => hf i r))
  simp only [mean,twenty,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  exact congrArg (fun t : ℝ => t / 20) (sum_congr rfl fun i _ => he i)

end
end Paper.RouteEstimates
