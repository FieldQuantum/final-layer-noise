import Paper.RouteStatisticsKernel
import Paper.RouteStatisticsRows
import Paper.RouteEstimatesHaar

/-!
# SM S10. Standard errors for rectangular SU(4) circuits

Each independent circuit is sampled from product Haar measure on the
specified rectangular matching schedule. The observation kernel draws
the whole finite collection of ideal records and masks for this circuit.
The two theorems identify the population target and both variance terms
for an arbitrary normalized mask law, including fixed-size erasures.
-/

set_option autoImplicit false
namespace Paper.RouteStatistics
open Finset MeasureTheory Paper.ObservableMean Paper.Empirical Paper.Empirical.Sharing
open Paper.RouteEstimates Paper.RouteEstimates.Rectangle
open Paper.SpecialUnitary (productHaar)
noncomputable section

variable {r c C B M : ℕ} {q : Masks r c → ℝ}

private theorem row_measurable (d w : ℕ) (S : Masks r c) (x : Cell r c → Bool) :
    Measurable (fun U => rowChange (born r c d U) S w x) := by
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
  by_cases hi : i ∈ retained S
  · simp only [changeAt, if_pos hi]
    exact continuous_abs.measurable.comp
      ((measurable_one (born_measurable r c d) _ i x).sub
        (measurable_one (born_measurable r c d) _ i x))
  · simp only [changeAt, if_neg hi]
    exact measurable_const

private theorem row_bound (hr : 0 < r) (hc : 0 < c) (d w : ℕ)
    (U : Ensemble r c d) (S : Masks r c) (x : Cell r c → Bool) :
    |rowChange (born r c d U) S w x| ≤ 1 := by
  have h : (0 : ℝ) < c := by exact_mod_cast hc
  rw [rowChange, abs_div, abs_of_pos h, div_le_one h]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ bottom r c, (1:ℝ) := sum_le_sum fun i _ => by
      obtain ⟨ha, hb⟩ := change_range (born_nonneg U) S w i x
      rw [abs_of_nonneg ha]
      exact hb
    _ = _ := by simp [bottom_card hr]

/-- One independently drawn mask per record. A sample of C circuits
with M records each has the between-circuit variance plus the conditional
single-pair variance divided by M, all divided by C. -/
theorem haar_fresh (hr : 0 < r) (hc : 0 < c) (hq : ∀ S, 0 ≤ q S)
    (sq : ∑ S, q S = 1) (d w : ℕ) (hC : 1 < C) (hM : 0 < M) :
    let law := fun U => joint q (fun _ => born r c d U)
    let point := fun U (t : PairSample r c) => rowChange (born r c d U) t.1 w t.2
    Reports (productHaar (Index r c d))
      (fun U (a : Fin M → PairSample r c) => iid (law U) a)
      (fun U a => empirical (point U) a) C (circuitMean q d w)
      (fun U => variance (law U) (point U) / M) := by
  intro law point
  have hs (U) : ∑ t, law U t = 1 := joint_sum sq (fun _ => born_sum U)
  refine kernel_se _ ?_ ?_ (fun U => iid_sum (hs U) M) ?_ ?_ ?_ ?_ hC
  · intro z
    exact Finset.measurable_prod _ fun j _ =>
      measurable_const.mul (born_measurable r c d (z j).2)
  · exact fun U => iid_nonneg (joint_nonneg hq (fun _ => born_nonneg U))
  · intro z
    exact Measurable.div_const (Finset.measurable_sum _ fun j _ =>
      row_measurable d w (z j).1 (z j).2) _
  · exact fun U z => empirical_bound (f := point U)
      (fun t => row_bound hr hc d w U t.1 t.2) z
  · exact fun U => (fresh sq (born_sum U) w hM).trans (mask_average _ q w).symm
  · exact fun U => iid_variance (hs U) hM (point U)

/-- All B masks are evaluated on the same M records. The conditional
variance retains the separate mask, record and interaction terms. -/
theorem haar_crossed (hr : 0 < r) (hc : 0 < c) (hq : ∀ S, 0 ≤ q S)
    (sq : ∑ S, q S = 1) (d w : ℕ) (hC : 1 < C) (hM : 0 < M) (hB : 0 < B) :
    Reports (productHaar (Index r c d))
      (fun U (t : CrossSample r c B M) => joint (iid q) (fun _ => iid (born r c d U)) t)
      (fun U t => crossed (born r c d U) w t.1 t.2) C (circuitMean q d w)
      (fun U => crossedVariance q (born r c d U)
        (fun S => rowChange (born r c d U) S w) B M) := by
  refine kernel_se _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hC
  · intro z
    exact measurable_const.mul (Finset.measurable_prod _ fun j _ =>
      born_measurable r c d (z.2 j))
  · exact fun U => joint_nonneg (iid_nonneg hq) (fun _ => iid_nonneg (born_nonneg U))
  · exact fun U => joint_sum (iid_sum sq B) (fun _ => iid_sum (born_sum U) M)
  · intro z
    refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
    exact Measurable.div_const (Finset.measurable_sum _ fun j _ =>
      row_measurable d w (z.1 j) (z.2 i)) _
  · intro U t
    exact empirical_bound (f := fun x => empirical
      (fun S => rowChange (born r c d U) S w x) t.1)
      (fun x => empirical_bound (f := fun S => rowChange (born r c d U) S w x)
        (fun S => row_bound hr hc d w U S x) t.1) t.2
  · exact fun U => (shared sq (born_sum U) w hM hB).trans (mask_average _ q w).symm
  · exact fun U => crossed_variance sq (born_sum U)
      (fun S => rowChange (born r c d U) S w) hB hM

end
end Paper.RouteStatistics
