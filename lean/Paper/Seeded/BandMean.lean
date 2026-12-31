import Paper.Seeded.BandChain
import Paper.Seeded.PrecisionBounds

/-!
# Haar expectation of the two-order comparison

This is the input to the row and block estimates in arXiv SM 'sm:bands'.
The retained set T is fixed here. Each residual is an integral of a norm
over the actual circuit law. Pointwise comparisons are integrated only
after proving integrability of both sides.
-/
set_option autoImplicit false
namespace Paper.Seeded.BandMean

open Finset MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.HaarMeasure Paper.Seeded.Sampler Paper.Seeded.MainTheorems
open Paper.Seeded.SingleSiteConcrete Paper.Seeded.CoarseGrid Paper.Seeded.BandGeometry Paper.Seeded.BandChain

noncomputable section

theorem nonneg (L d : ℕ) (B C : Finset (Site L)) (i : Site L) :
    0 ≤ meanResidual L d B C i :=
  integral_nonneg fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

variable {L d : ℕ}

/-- Average over U after comparing the distributions for each U. The block
term uses all retained sites in the remote past. The row term uses exactly
the sites in the enlarged prefix that fall outside the sampler's window. -/
theorem tv_bound (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) :
    (∫ U, tv (marginalDist (circuitBorn L d U) T) (rowSampler (circuitBorn L d U) T w)
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
    (∑ i ∈ T, (meanResidual L d (T ∩ blockPrefix d w i) (T ∩ earlier d w (bandRow d i)) i +
               meanResidual L d (retainedWindow T w i) ((T ∩ rowPrefix d w i) \ retainedWindow T w i) i)) / 2 := by
  have hb (i : Site L) := integrable_residualNorm (d := d)
    (T ∩ blockPrefix d w i) (T ∩ earlier d w (bandRow d i)) i
  have hr (i : Site L) := integrable_residualNorm (d := d)
    (retainedWindow T w i) ((T ∩ rowPrefix d w i) \ retainedWindow T w i) i
  refine (integral_mono (integrable_tv_retained T w)
    ((integrable_finset_sum T fun i _ => (hb i).add (hr i)).div_const 2)
    (fun U => rowSampler_residual_bound (circuitBorn_nonneg L d U)
      (circuitBorn_sum L d U) hd hN T w)).trans_eq ?_
  rw [integral_div, integral_finset_sum _ fun i _ => (hb i).add (hr i)]
  congr 1
  exact sum_congr rfl fun i _ => integral_add (hb i) (hr i)

open Paper.Seeded.FinitePrecision Paper.Seeded.GatePrecision

/-- Same two averages for the encoded gate sampler. The error ε/2 pays for
the numerical approximation and finite random words in the retained
draws. The retained set is still fixed, so there is no mask-draw cost. -/
theorem rounded_tv_bound (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let b := coinBits (L * L) ε
    (∫ U, tv (marginalDist (circuitBorn L d U) T) ((rule U (L * L + b) b).law T w)
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
    (∑ i ∈ T, (meanResidual L d (T ∩ blockPrefix d w i) (T ∩ earlier d w (bandRow d i)) i +
               meanResidual L d (retainedWindow T w i) ((T ∩ rowPrefix d w i) \ retainedWindow T w i) i)) / 2 +
      ε / 2 := by
  intro b
  have hL : 1 ≤ L := hN.trans (Nat.div_le_self _ _)
  have hn : 0 < L * L := Nat.mul_pos hL hL
  have hb (i : Site L) := integrable_residualNorm (d := d)
    (T ∩ blockPrefix d w i) (T ∩ earlier d w (bandRow d i)) i
  have hr (i : Site L) := integrable_residualNorm (d := d)
    (retainedWindow T w i) ((T ∩ rowPrefix d w i) \ retainedWindow T w i) i
  have hi := (integrable_finset_sum T fun i _ => (hb i).add (hr i)).div_const 2
  refine (integral_mono (integrable_gate_tv (d := d) T w (L * L + b) b)
    (hi.add (integrable_const (ε / 2))) (fun U => ?_)).trans_eq ?_
  · have hp := circuitBorn_nonneg L d U
    have he := rounded_bound hp (circuitBorn_sum L d U) hd hN
      (rule_accuracy U (L * L + b) b) T w
    simp_rw [blockGap_residual hp hd hN, rowGap_residual hp hd hN] at he
    exact he.trans (add_le_add le_rfl (dyadic_budget hn hε))
  · rw [integral_add' hi (integrable_const (ε / 2)), integral_div,
      integral_finset_sum _ fun i _ => (hb i).add (hr i)]
    congr 1
    · congr 1
      exact sum_congr rfl fun i _ => integral_add (hb i) (hr i)
    · simp

end
end Paper.Seeded.BandMean
