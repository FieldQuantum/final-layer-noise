import Paper.RouteStatisticsDesign
import Paper.RouteEstimatesRecords

/-!
# SM S10. Error bars for the two last-row sampling designs

These formulas apply to any finite circuit distribution and identify
the contributions to the mean square of the error bar. The circuit
is the outer sampling unit even if the same ideal record is used with
several masks. The final arithmetic identity applies to observed data
without a distributional assumption.
-/

set_option autoImplicit false
namespace Paper.RouteStatistics
open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.RouteEstimates Paper.RouteEstimates.Rectangle
noncomputable section

variable {U : Type} [Fintype U] {r c C B M : ℕ}
  {ρ : U → ℝ} {q : U → Masks r c → ℝ} {P : U → Law r c}

abbrev PairSample (r c : ℕ) := Masks r c × (Cell r c → Bool)
abbrev CrossSample (r c B M : ℕ) :=
  (Fin B → Masks r c) × (Fin M → Cell r c → Bool)

def rowTarget (q : Masks r c → ℝ) (P : Law r c) (w : ℕ) :=
  (∑ i ∈ bottom r c, mean q (fun S => delta P S w i)) / c

/-- Fresh mask for each record, as in the depth-six experiment. The
number of records per circuit divides only the within-circuit variance. -/
theorem fresh_se (sρ : ∑ u, ρ u = 1) (sq : ∀ u, ∑ S, q u S = 1)
    (sp : ∀ u, ∑ x, P u x = 1) (w : ℕ) (hc : 1 < C) (hm : 0 < M) :
    let law := fun u => joint (q u) (fun _ => P u)
    let point := fun u (z : PairSample r c) => rowChange (P u) z.1 w z.2
    let stat := fun t : U × (Fin M → PairSample r c) => empirical (point t.1) t.2
    mean (iid (joint ρ (fun u => iid (law u))))
        (fun ts : Fin C → U × (Fin M → PairSample r c) => circuitSE stat ts ^ 2) =
      (variance ρ (fun u => rowTarget (q u) (P u) w) +
        mean ρ (fun u => variance (law u) (point u) / M)) / C := by
  intro law point stat
  have sl (u : U) : ∑ z, law u z = 1 := joint_sum (sq u) (fun _ => sp u)
  have e (u : U) : mean (iid (law u)) (fun a : Fin M → PairSample r c =>
      empirical (point u) a) = rowTarget (q u) (P u) w :=
    fresh (sq u) (sp u) w hm
  unfold stat
  rw [circuit_variance sρ (fun u => iid_sum (sl u) M)
    (fun u (a : Fin M → PairSample r c) => empirical (point u) a) hc]
  simp only [e, fun u => iid_variance (sl u) hm (point u)]

/-- At depth eight the records are crossed with the masks. The two arrays
are independent conditional on the given circuit. Their Cartesian product
enters the statistic as one circuit result. -/
theorem crossed_se (sρ : ∑ u, ρ u = 1) (sq : ∀ u, ∑ S, q u S = 1)
    (sp : ∀ u, ∑ x, P u x = 1) (w : ℕ) (hc : 1 < C) (hm : 0 < M) (hb : 0 < B) :
    let law := fun u (z : CrossSample r c B M) => joint (iid (q u)) (fun _ => iid (P u)) z
    let stat := fun t : U × CrossSample r c B M => crossed (P t.1) w t.2.1 t.2.2
    mean (iid (joint ρ law))
        (fun ts : Fin C → U × CrossSample r c B M => circuitSE stat ts ^ 2) =
      (variance ρ (fun u => rowTarget (q u) (P u) w) +
        mean ρ (fun u => crossedVariance (q u) (P u)
          (fun S => rowChange (P u) S w) B M)) / C := by
  intro law stat
  have sl (u : U) : ∑ z : CrossSample r c B M, law u z = 1 :=
    joint_sum (iid_sum (sq u) B) (fun _ => iid_sum (sp u) M)
  let f := fun u (a : CrossSample r c B M) => crossed (P u) w a.1 a.2
  have e (u : U) : mean (law u) (f u) = rowTarget (q u) (P u) w :=
    shared (sq u) (sp u) w hm hb
  have v (u : U) : variance (law u) (f u) =
      crossedVariance (q u) (P u) (fun S => rowChange (P u) S w) B M :=
    crossed_variance (sq u) (sp u) (fun S => rowChange (P u) S w) hb hm
  unfold stat
  rw [circuit_variance sρ sl f hc]
  simp only [e, v]

/-- A direct formula from the observed record sums. The outer denominator
uses C circuit units. No covariance is discarded within one unit,
regardless of how the entries were drawn. -/
theorem record_sums (ys : Fin C → Fin M → ℝ) (hc : 1 < C) (hm : 0 < M) :
    let z := fun i => ∑ j, ys i j
    let stat := fun y : Fin M → ℝ => empirical id y
    empirical stat ys = (∑ i, z i) / ((M : ℝ) * C) ∧
      circuitSE stat ys ^ 2 =
        ((C : ℝ) * (∑ i, z i ^ 2) - (∑ i, z i) ^ 2) /
          ((M : ℝ)^2 * (C : ℝ)^2 * ((C : ℝ)-1)) := by
  intro z stat
  have h : (1 : ℝ) < C := by exact_mod_cast hc
  have hn := (sub_pos.mpr h).ne'
  have av : empirical stat ys = (∑ i, z i) / ((M : ℝ) * C) := by
    simp only [stat, z, empirical, id_eq, ← sum_div, div_div]
  have hs : (∑ i, stat (ys i) ^ 2) = (∑ i, z i ^ 2) / (M : ℝ) ^ 2 := by
    simp only [stat, z, empirical, id_eq, div_pow, ← sum_div]
  refine ⟨av, ?_⟩
  rw [circuitSE_sq _ _ hc, batch_center stat ys 0 (by omega)]
  simp only [sub_zero, av, hs]
  field_simp
  ring

end
end Paper.RouteStatistics
