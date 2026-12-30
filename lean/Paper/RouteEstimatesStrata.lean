import Paper.RouteEstimatesAnalytic
import Paper.RouteEstimatesLayers

/-!
# SM S9. Analytic strata may depend on the requested depth

The cache is drawn once with the full-depth conditioning event. At each
depth one can credit every path in a known invisible set to a sampled
clear score, with the exact weight of that set. One example consists
of all trajectories that are clear through the current depth.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Sycamore

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.Empirical.Conditional Paper.Circuit
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {layer : I → Fin 81} {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
  {w : ∀ i, A i → ℝ} {z : ∀ i, A i} {m : Fin 41 → ℕ}

def clearThrough (layer : I → Fin 81) (z : ∀ i, A i) (d : Fin 41) :=
  univ.filter fun x => portion (through layer d) x = portion (through layer d) z

theorem clear_weight (sw : ∀ i, ∑ a, w i a = 1) (layer : I → Fin 81)
    (z : ∀ i, A i) (d : Fin 41) :
    (∑ x ∈ clearThrough layer z d, product w x) =
      product (portion (through layer d) w) (portion (through layer d) z) := by
  have h := prefix_mean w sw (through layer d)
    (fun x => if x = portion (through layer d) z then 1 else 0)
  simpa [clearThrough,mean,sum_filter] using h

def corrected (w : ∀ i, A i → ℝ) (z : ∀ i, A i) (H : Finset (∀ i, A i))
    (m : Fin 41 → ℕ) (d : Fin 41) (P : (V → Bool) → ℝ) :=
  analytic (product w) z H (fun _ => observe m d (linear P))

theorem analytic_xeb (hw : ∀ i a, 0 ≤ w i a) (sw : ∀ i, ∑ a, w i a = 1)
    (hz : product w z < 1) (G : Schedule A layer V) (e : V ↪ Site L)
    (d : Fin 41) (hm : 0 < m d) {H : Finset (∀ i, A i)} (hH : z ∈ H)
    (hinv : ∀ x ∈ H, born G d (portion (through layer d) x) = ideal (born G) z d) :
    let K := realized (born G) e
    let P := ideal (born G) z d
    mean (paths (product w) z m K) (corrected w z H m d P) = target w z (born G) e d := by
  intro K P
  have sk (x : ∀ i, A i) (j : Fin 41) : ∑ y, K x j y = 1 :=
    output_sum (fun _ _ => bornProb_nonneg _) (born_sum G) e _ _
  have he (x : ∀ i, A i) (hx : x ∈ H) : K x d = K z d :=
    congrArg (fun p => Calibration.fairProposal 0.026 p e 5) (hinv x hx)
  have h := (patch_expectation hw sw hz G e d hm).1
  rw [fourXEB_eq _ _ _ hm,paths,statistic,
    four_mean (nonneg_product hw) (sum_product sw) hz (fun x => streams_sum m (sk x))] at h
  refine Eq.trans (analytic_mean (nonneg_product hw) (sum_product sw) hz
    (fun x => streams_sum m (sk x)) hH (fun _ => observe m d (linear P)) ?_) h
  intro x hx
  rw [streams_mean (sk x) d hm,streams_mean (sk z) d hm,he x hx]

theorem clear_xeb (hw : ∀ i a, 0 ≤ w i a) (sw : ∀ i, ∑ a, w i a = 1)
    (hz : product w z < 1) (G : Schedule A layer V) (e : V ↪ Site L)
    (d : Fin 41) (hm : 0 < m d) :
    let K := realized (born G) e
    let P := ideal (born G) z d
    mean (paths (product w) z m K) (corrected w z (clearThrough layer z d) m d P) =
      target w z (born G) e d :=
  analytic_xeb hw sw hz G e d hm (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    (fun _ hx => congrArg (born G d) (mem_filter.mp hx).2)

end
end Paper.RouteEstimates.Sycamore
