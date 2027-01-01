import Paper.ReleaseRowsSelection
import Paper.ReleaseRowsMoments
import Paper.NewBandMask

/-!
# Conditional error for all complete rows of a physical window (SM S4)

The comparison begins at the actual measured distribution. It first
forgets the unselected losses pointwise, then integrates over the
circuit, and finally applies the conditional law of the selected tuple.
The test on flags may single out any pattern, even one of mass zero.
-/
set_option autoImplicit false
namespace Paper.ReleaseRows
open Finset Real FinalLayer MeasureTheory
open Paper.Circuit Paper.Sampler Paper.GroupOrder Paper.BandFlags Paper.CycleCircuit
open Paper.SingleSiteConcrete (patternWeight chosenBlocks chosenBlocks_distinct_rows succRows)
open Paper.RoutePrior (CompactRate F integral_F)
open Paper.BlockIteration (selected)
open Paper.DepthGeometry (Cyclic)
open Paper.SpecialUnitary
noncomputable section

variable {L N D w d : ℕ} {G : Partition L N D} {i : Site L} {B : Finset (Site L)}
  {σ : ℕ → Fin 4} {W : Site L → Gate Qubit} {γ H lam q r η : ℝ}

private theorem selected_subset (J : Picks G w i) (S : Finset (Site L)) :
    selected (tuple J (flags (rep J) S)) ⊆ oldOf w i \ (univ \ S) := by
  intro x hx
  obtain ⟨hs,hy⟩ := mem_inter.mp ((selection J S).1 hx)
  exact mem_sdiff.mpr ⟨hy,fun hh => (mem_sdiff.mp hh).2 hs⟩

/-- No expectation and no independence assumption are needed to delete
only the selected old losses in the majorant. -/
theorem pointwise (J : Picks G w i) (S : Finset (Site L)) (hi : i ∉ S)
    (hB : retainedWindow (univ \ S) w i = B)
    {p : (Site L → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) :
    deltaSite p (univ \ S) w i ≤
      residualNorm (sumOut (selected (tuple J (flags (rep J) S)))
        (residualTable p B (oldOf w i) i)) := by
  rw [deltaSite_eq_residual_norm hp _ _ (mem_sdiff.mpr ⟨mem_univ i,hi⟩),hB]
  exact residual_monotone (selected_subset J S) _

/-- At a fixed compatible mask, integrate the pointwise comparison over
the same physical circuit with its specified local readout bases. -/
theorem shift_le (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (J : Picks G w i) (S : Finset (Site L)) (hi : i ∉ S)
    (hB : retainedWindow (univ \ S) w i = B) :
    NewBand.shift σ d w W i S ≤
      F σ d W B (oldOf w i) i (selected (tuple J (flags (rep J) S))) := by
  subst B
  have hBY : Disjoint (retainedWindow (univ \ S) w i) (oldOf w i) := by
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
  refine integral_mono ?_ (integral_F hσ hL hd W hBY i _).1
    (fun _ => pointwise J S hi rfl (bornProb_nonneg _))
  refine (integral_F hσ hL hd W hBY i (oldOf w i \ (univ \ S))).1.congr
    (Filter.Eventually.of_forall fun U => ?_)
  exact (deltaSite_eq_residual_norm (p := measurement σ L d W U)
    (bornProb_nonneg _) (univ \ S) w (mem_sdiff.mpr ⟨mem_univ i,hi⟩)).symm

/-- One application of the iterated block estimate on the selected
coordinates. Includes m = 0, with no restriction on the target row. -/
theorem iteration (h : NewBand.Whole G σ d w W i H lam q)
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (hB : B ⊆ windowOf w i)
    (hu : CompactRate (D^2) r η) (hr : 0 < r) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hH : 0 ≤ H) (hl : 0 < lam) (hpay : η*(1/r-1) ≤ lam/2)
    (pat : Pattern G w i) :
    (∑ J : BlockIteration.Picks (selectedBlocks G w i pat),
      F σ d W B (oldOf w i) i (selected J)) /
        Fintype.card (BlockIteration.Picks (selectedBlocks G w i pat)) ≤
      H*(exp (-lam/2*w) + (1-η+η/r*q)^min w (succRows pat).card) := by
  let p := chosenBlocks w pat
  let a := fun j => ((p j).1.val,(p j).2.val)
  have he := NewBand.selected_bound h hσ hL hd hB hu hr hη hη' hH hl
    (min_le_right (succRows pat).card w) hpay a
    (fun j => blocks_grid G w i (p j))
    (fun _ _ hne he => chosenBlocks_distinct_rows w pat hne (Fin.ext he))
    (fun j => blocks_old G w i (p j))
  simpa only [RoutePrior.average,empty_union,min_comm (succRows pat).card w] using he

/-- Test the true target error against any nonnegative flag statistic.
The dependence on the unselected loss mask remains on the left. -/
theorem weighted_error (h : NewBand.Whole G σ d w W i H lam q)
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1)) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hu : CompactRate (D^2) r η) (hr : 0 < r) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hH : 0 ≤ H) (hl : 0 < lam) (hpay : η*(1/r-1) ≤ lam/2)
    (z : Pattern G w i → ℝ) (hz : ∀ pat, 0 ≤ z pat) :
    conditional G γ w i B (fun J S => z (flags (rep J) S) * NewBand.shift σ d w W i S) ≤
      ∑ pat, patternWeight γ pat *
        (z pat * (H*(exp (-lam/2*w) + (1-η+η/r*q)^min w (succRows pat).card))) := by
  let f := fun (pat : Pattern G w i) (J : BlockIteration.Picks (selectedBlocks G w i pat)) =>
    z pat * F σ d W B (oldOf w i) i (selected J)
  refine le_trans ?_ ((selected_law G hB hm f).le.trans ?_)
  · exact conditional_mono h₀ h₁ hm fun J S hi hb =>
      mul_le_mul_of_nonneg_left (shift_le hσ hL hd W J S hi hb) (hz _)
  · refine sum_le_sum fun pat _ => mul_le_mul_of_nonneg_left ?_
      (show 0 ≤ patternWeight γ pat from prod_nonneg fun _ _ => ite_nonneg h₀ (sub_nonneg.mpr h₁))
    unfold f
    rw [← mul_sum,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (iteration h hσ hL hd hB hu hr hη hη' hH hl hpay pat) (hz pat)

/-- Contribution at one fixed flag vector. This joint-mass formulation
also covers zero-probability patterns without dividing by their mass. -/
theorem flag_error (h : NewBand.Whole G σ d w W i H lam q)
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1)) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hu : CompactRate (D^2) r η) (hr : 0 < r) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hH : 0 ≤ H) (hl : 0 < lam) (hpay : η*(1/r-1) ≤ lam/2)
    (pat : Pattern G w i) :
    conditional G γ w i B (fun J S =>
      if flags (rep J) S = pat then NewBand.shift σ d w W i S else 0) ≤
      patternWeight γ pat * (H*(exp (-lam/2*w) + (1-η+η/r*q)^min w (succRows pat).card)) := by
  have hx := weighted_error h hσ hL hd hB hm h₀ h₁ hu hr hη hη' hH hl hpay
    (fun a => if a = pat then 1 else 0) (fun _ => ite_nonneg zero_le_one le_rfl)
  simpa only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true] using hx

/-- The conditional error depends on the binomial moment for every
complete physical row. No lower bound on k is needed at this stage. -/
theorem window_error (h : NewBand.Whole G σ d w W i H lam q)
    (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (hB : B ⊆ windowOf w i)
    (hm : 0 < joint γ w i B (fun _ => 1)) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hu : CompactRate (D^2) r η) (hr : 0 < r) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hH : 0 ≤ H) (hl : 0 < lam) (hpay : η*(1/r-1) ≤ lam/2) :
    let k := count G w i
    let p := 1-(1-γ)^N
    let a := 1-η+η/r*q
    joint γ w i B (NewBand.shift σ d w W i) / joint γ w i B (fun _ => 1) ≤
      H*(exp (-lam/2*w) + ∑ A : Finset (Fin k), maskWeight p A * a^min w A.card) := by
  intro k p a
  have hx := weighted_error h hσ hL hd hB hm h₀ h₁ hu hr hη hη' hH hl hpay
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at hx
  rw [ignore_picks] at hx
  refine hx.trans_eq ?_
  rw [LiteralScale.row_law γ N (fun A : Finset (Fin k) => H*(exp (-lam/2*w)+a^min w A.card))]
  have hn : ∑ A : Finset (Fin k), maskWeight p A = 1 := by
    simpa only [powerset_univ] using mask_normalized (I := Fin k) p
  change (∑ A : Finset (Fin k), maskWeight p A * (H*(exp (-lam/2*w)+a^min w A.card))) = _
  simp_rw [mul_left_comm (maskWeight p _) H]
  rw [← mul_sum]
  simp_rw [mul_add]
  rw [sum_add_distrib,← sum_mul,hn,one_mul,mul_add]

end
end Paper.ReleaseRows
