import Paper.GroupCostPair

/-! The measured two-point expectation is exactly the Born-weighted change
in the conditional spin upon revealing a single bit. The equality and the
subsequent triangle inequality use the same schedule throughout. -/
set_option autoImplicit false

namespace Paper.GroupCost
open Finset Real MeasureTheory FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.HaarMeasure Paper.Sampler
open Paper.CircuitDisintegration (unifBool integral_unifBool measurable_prod_finite_right)
open Paper.MainTheorems (avg_cellEntries_eq_sum_condCovOn)
noncomputable section

variable {σ : ℕ → Fin 4}

theorem sampler_eq_marginal {L d : ℕ} (M_sites : Finset (Site L))
    (U : Gates σ L d)
    (y : {x : Site L // x ∈ M_sites} → Bool) :
    Paper.Sampler.marginalDist (born σ L d U) M_sites y =
      ShellCut.marginal σ L d M_sites U y := by
  unfold Paper.Sampler.marginalDist marginalOn ShellCut.marginal
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact agreeOn_pad_iff Subset.rfl y x

/-- Integral covariance test with the two endpoints included in the measured set. -/
theorem pairMean_eq_integral_condCovOn {L d : ℕ}
    (A : Finset (Site L)) {i₀ j₀ : Site L} (hij : i₀ ≠ j₀) (hiA : i₀ ∉ A) (hjA : j₀ ∉ A) :
    let M : Finset (Site L) := insert i₀ (insert j₀ A)
    let i_sub : {x : Site L // x ∈ M} := ⟨i₀, mem_insert_self _ _⟩
    let j_sub : {x : Site L // x ∈ M} := ⟨j₀, mem_insert_of_mem (mem_insert_self _ _)⟩
    pairMean (ShellCut.flipMeasure σ L d M)
      (fun u => ShellCut.marginal σ L d M u.1) Prod.snd i_sub j_sub =
    ∫ U, (∑ x : Site L → Bool, born σ L d U x * |condCovOn (born σ L d U) A i₀ j₀ x|)
      ∂circuitHaar (Index σ L d) := by
  intro M i_sub j_sub
  set μU := circuitHaar (Index σ L d)
  set μz := unifBool {x : Site L // x ∈ M}
  -- Domination by the integrable total mass also covers zero probability records.
  have hmeas_q : ∀ y : {x : Site L // x ∈ M} → Bool,
      Measurable (fun U => ShellCut.marginal σ L d M U y) := fun y =>
    Finset.measurable_sum _ fun x _ => (born_continuous σ L d x).measurable
  have hmeas_entry : ∀ y : {x : Site L // x ∈ M} → Bool,
      Measurable (fun U => entry (ShellCut.marginal σ L d M U) y) := fun y =>
    ((measurable_const.mul (hmeas_q y)).div measurable_const)
  have hmeas_prod : Measurable (fun u : (Gates σ L d) ×
        ({x : Site L // x ∈ M} → Bool) =>
      cellEntries (fun v => ShellCut.marginal σ L d M v.1) Prod.snd i_sub j_sub mass u *
      |cellEntries (fun v => ShellCut.marginal σ L d M v.1) Prod.snd i_sub j_sub spinCov u|) := by
    refine measurable_prod_finite_right fun z => ?_
    unfold cellEntries mass spinCov
    dsimp only
    have ha := hmeas_entry z
    have hb := hmeas_entry (invertBit z j_sub)
    have hc := hmeas_entry (invertBit z i_sub)
    have hd := hmeas_entry (invertBit (invertBit z i_sub) j_sub)
    have hms := ((ha.add hb).add hc).add hd
    exact hms.mul (continuous_abs.measurable.comp ((((ha.sub hb).sub hc).add hd).div hms |>.sub
      ((((ha.add hb).sub hc).sub hd).div hms |>.mul ((((ha.sub hb).add hc).sub hd).div hms))))
  have hint_prod : Integrable (fun u : (Gates σ L d) ×
        ({x : Site L // x ∈ M} → Bool) =>
      cellEntries (fun v => ShellCut.marginal σ L d M v.1) Prod.snd i_sub j_sub mass u *
      |cellEntries (fun v => ShellCut.marginal σ L d M v.1) Prod.snd i_sub j_sub spinCov u|)
      (ShellCut.flipMeasure σ L d M) := by
    have ⟨hmi, _⟩ := ShellCut.flipMeasure_cellEntries_mass_eq_one σ L d M i_sub j_sub
    refine Integrable.mono' hmi hmeas_prod.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    have he : ∀ y, 0 ≤ entry (ShellCut.marginal σ L d M u.1) y := fun y =>
      div_nonneg (mul_nonneg (by positivity) (ShellCut.marginal_nonneg σ L d M u.1 y)) (by norm_num)
    have hnn : 0 ≤ cellEntries (fun v => ShellCut.marginal σ L d M v.1) Prod.snd i_sub j_sub mass u *
        |cellEntries (fun v => ShellCut.marginal σ L d M v.1) Prod.snd i_sub j_sub spinCov u| := by
      refine mul_nonneg ?_ (abs_nonneg _)
      unfold cellEntries mass; exact add_nonneg (add_nonneg (add_nonneg (he _) (he _)) (he _)) (he _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact weighted_le (he _) (he _) (he _) (he _)
  unfold pairMean ShellCut.flipMeasure at hint_prod ⊢
  rw [integral_prod _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [integral_unifBool, one_div]
  have heq_f : (fun z : {x : Site L // x ∈ M} → Bool =>
      cellEntries (fun v : (Gates σ L d) × ({x : Site L // x ∈ M} → Bool) =>
          ShellCut.marginal σ L d M v.1) Prod.snd i_sub j_sub mass (U, z) *
        |cellEntries (fun v : (Gates σ L d) × ({x : Site L // x ∈ M} → Bool) =>
          ShellCut.marginal σ L d M v.1) Prod.snd i_sub j_sub spinCov (U, z)|) =
      fun z : {x : Site L // x ∈ M} → Bool =>
        cellEntries (fun _ : Unit => Paper.Sampler.marginalDist (born σ L d U) M) (fun _ => z) i_sub j_sub mass () *
          |cellEntries (fun _ : Unit => Paper.Sampler.marginalDist (born σ L d U) M) (fun _ => z) i_sub j_sub spinCov ()| := by
    funext z
    have hq : ShellCut.marginal σ L d M U = Paper.Sampler.marginalDist (born σ L d U) M :=
      funext fun y => (sampler_eq_marginal (σ := σ) (d := d) M U y).symm
    unfold cellEntries; dsimp only; rw [hq]
  rw [heq_f]
  exact avg_cellEntries_eq_sum_condCovOn (born_nonneg σ L d U) A hij hiA hjA

variable {L d : ℕ} {B C D : Finset (Site L)} {i j : Site L}

theorem meanResidual_empty (σ : ℕ → Fin 4) (L d : ℕ) (B : Finset (Site L)) (i : Site L) :
    meanResidual σ L d B ∅ i = 0 := by
  have hz (U : Gates σ L d) :
      residualNorm (residualTable (born σ L d U) B ∅ i) = 0 := by
    rw [residualNorm_eq_prediction_diff (born_nonneg σ L d U) (disjoint_empty_right B) i]
    simp
  simp only [meanResidual, hz, integral_zero]

/-- Reveal C before D. Both steps are evaluated against the same Born law. -/
theorem meanResidual_union_le_add (i : Site L)
    (hbc : Disjoint B C) (hbd : Disjoint B D) (hcd : Disjoint C D) :
    meanResidual σ L d B (C ∪ D) i ≤
      meanResidual σ L d B C i + meanResidual σ L d (B ∪ C) D i := by
  have h₁ := integrable_residualNorm (σ := σ) (d := d) B C i
  have h₂ := integrable_residualNorm (σ := σ) (d := d) (B ∪ C) D i
  unfold meanResidual
  rw [← integral_add h₁ h₂]
  refine integral_mono (integrable_residualNorm B (C ∪ D) i) (h₁.add h₂) fun U => ?_
  have hp := born_nonneg σ L d U
  dsimp only
  rw [residualNorm_eq_prediction_diff hp (disjoint_union_right.mpr ⟨hbc, hbd⟩) i,
    residualNorm_eq_prediction_diff hp hbc i,
    residualNorm_eq_prediction_diff hp (disjoint_union_left.mpr ⟨hbd, hcd⟩) i,
    ← union_assoc, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add, add_comm]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hp x)

/-- The exact spin shift of one revealed bit is the Haar-averaged
absolute covariance in the two-point estimate. -/
theorem meanResidual_singleton_eq_pairMean
    (hij : i ≠ j) (hiB : i ∉ B) (hjB : j ∉ B) :
    let S := insert i (insert j B)
    let a : ↥S := ⟨i, mem_insert_self _ _⟩
    let b : ↥S := ⟨j, mem_insert_of_mem (mem_insert_self _ _)⟩
    meanResidual σ L d B {j} i =
      pairMean (ShellCut.flipMeasure σ L d S)
        (fun u => ShellCut.marginal σ L d S u.1) Prod.snd a b := by
  dsimp only
  rw [pairMean_eq_integral_condCovOn B hij hiB hjB]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  have hp := born_nonneg σ L d U
  rw [residualNorm_eq_prediction_diff hp (disjoint_singleton_right.mpr hjB) i]
  have H := revelation_history hp B i [j]
  have h : 0 < [j].length := by simp
  have he := reveal_l1 hp (H.reveals 0 h) (H.means 0 h.le) (H.means 1 h) (H.cov 0 h)
  simpa using he

/-- A per-site bound on every admissible one-bit reveal sums to a bound on
the full prediction shift. No hypothesis about a positive conditioning
probability is needed. -/
theorem meanResidual_le_sum {U : Site L → ℝ}
    (hBC : Disjoint B C) (hiB : i ∉ B) (hiC : i ∉ C)
    (hp : ∀ (S : Finset (Site L)) (a b : ↥S),
      a.val = i → b.val ∈ C → S ⊆ insert i (B ∪ C) →
      pairMean (ShellCut.flipMeasure σ L d S)
        (fun u => ShellCut.marginal σ L d S u.1) Prod.snd a b ≤ U b.val) :
    meanResidual σ L d B C i ≤ ∑ j ∈ C, U j := by
  induction C using Finset.induction_on with
  | empty => rw [meanResidual_empty, sum_empty]
  | @insert j C hj ih =>
    have hjB : j ∉ B := fun h => disjoint_left.mp hBC h (mem_insert_self _ _)
    have hbc : Disjoint B C := hBC.mono_right (subset_insert _ _)
    have hiC' : i ∉ C := fun h => hiC (mem_insert_of_mem h)
    have hij : i ≠ j := fun h => hiC (mem_insert.mpr (Or.inl h))
    have hsub : insert i (B ∪ C) ⊆ insert i (B ∪ insert j C) :=
      insert_subset_insert i (union_subset_union Subset.rfl (subset_insert _ _))
    have hprev := ih hbc hiC' (fun S a b ha hb hS =>
      hp S a b ha (mem_insert_of_mem hb) (hS.trans hsub))
    have hstep : meanResidual σ L d (B ∪ C) {j} i ≤ U j := by
      have hiF : i ∉ B ∪ C := by simp [hiB, hiC']
      have hjF : j ∉ B ∪ C := by simp [hjB, hj]
      rw [meanResidual_singleton_eq_pairMean hij hiF hjF]
      exact hp _ _ _ rfl (mem_insert_self _ _) (by rw [union_insert])
    rw [sum_insert hj, add_comm, show insert j C = C ∪ {j} by ext; simp [or_comm]]
    exact (meanResidual_union_le_add i hbc (disjoint_singleton_right.mpr hjB)
      (disjoint_singleton_right.mpr hj)).trans (add_le_add hprev hstep)

/-- Uniform-price specialization. -/
theorem meanResidual_le_card_mul {U : ℝ}
    (hBC : Disjoint B C) (hiB : i ∉ B) (hiC : i ∉ C)
    (hp : ∀ (S : Finset (Site L)) (a b : ↥S),
      a.val = i → b.val ∈ C → S ⊆ insert i (B ∪ C) →
      pairMean (ShellCut.flipMeasure σ L d S)
        (fun u => ShellCut.marginal σ L d S u.1) Prod.snd a b ≤ U) :
    meanResidual σ L d B C i ≤ (C.card : ℝ) * U := by
  simpa only [sum_const, nsmul_eq_mul] using
    meanResidual_le_sum (U := fun _ => U) hBC hiB hiC hp

end
end Paper.GroupCost
