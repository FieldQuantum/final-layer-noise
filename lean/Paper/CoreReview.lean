import Paper.ArticleComplete
import Paper.OperationalBinary
import Paper.ArxivFigure
import Paper.CycleCircuitPrior

/-!
Independent checks against the arXiv export (30 December 2026).
Based on the S3 library at 725184d627c6fbf062578a0e62ac407cabdb5748.
Run from lean/ with lake build Paper.CoreReview. The joint verifier checks
the axiom dependencies of all eight theorems in this module.

Main lines 214–241 and SM lines 123–136. This file uses the explicit
depth construction. It never inserts d = 550 into the asymptotic S3 bound.
-/
set_option autoImplicit false
namespace CoreReview
open Real MeasureTheory FinalLayer
open Paper Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete
open Paper.CyclePrecision Paper.OracleInput
open Paper.SpecialUnitary (productHaar embed)
open Paper.AccuracyInput (Represents first_exists)
open Paper.ArxivFigure (order admissible)

/-- The multiplicative comparison is uniform below any fixed cap less than 1.
Adapted from the earlier project's ArxivConsequences.threshold. -/
theorem compare_threshold {ε ε₀ : ℝ} (he : 0 < ε) (hle : ε ≤ ε₀) (hu : ε₀ < 1) :
    log (2/ε) ≤ (1 + log 2 / log (1/ε₀)) * log (1/ε) := by
  have hp : 0 < ε₀ := he.trans_le hle
  have hp' : 0 < log (1/ε₀) := log_pos ((lt_div_iff₀ hp).mpr (by linarith))
  have hl := log_le_log (by positivity : 0 < 1/ε₀) (one_div_le_one_div_of_le he hle)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  rw [show (2:ℝ)/ε = 2*(1/ε) by ring, log_mul (by norm_num) (by positivity),
      add_mul, one_mul, add_comm (log 2)]
  exact add_le_add le_rfl ((div_mul_cancel₀ (log 2) hp'.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hl (div_nonneg h₂.le hp'.le)))

/-- One sampler for Figure 1a, with the three printed rate conditions.
The first is Theorem 1. The second is the sharper uniform SM result.
The third is Theorem 2 for a fixed accuracy range. Only A depends on ε₀.
The time bound includes tolerance input and holds for each random tape.
The integrand uses the distribution of the very same direct loop. -/
theorem main_results {d : ℕ} (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
    ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < 1 → ∃ A : ℝ, 0 < A ∧
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → ∀ (he : 0 < ε), ε < 1 →
    (Z * log (↑(L*L)/ε) / ↑(L*L) ≤ γ ∨
     Z * log (2/ε) ≤ ↑(L*L)*γ ∨
     (ε ≤ ε₀ ∧ A * log (1/ε) ≤ ↑(L*L)*γ)) →
    ∀ (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (b : ℕ → Bool) (hb : Represents b ε),
    ∀ o : Ensemble order L d → Service order L d, Service.Regular o →
    (∀ X, (o X).Model (embed X) γ T j) →
    let R := AccuracyInput.read b (first_exists hb he)
    let M := R.1
    let μ := productHaar (Index order L d)
    let err := fun X => tv (noisyBorn (depolarizingChannel γ h₀ h₁)
      (state order L d (embed X))) (LabelWords.empirical (fun s : Tape L M =>
        (OperationalCost.run (o X) K M none s).1))
    Integrable err μ ∧ (∫ X, err X ∂μ) ≤ ε ∧
    ∀ X, ∀ s : Tape L M,
      (R.2:ℝ) + ((OperationalCost.run (o X) K M none s).2:ℝ) ≤
        3 * (40*(2/ε+1)^2 + B*(↑(L*L)+2/ε+1)^q) := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Article.binary_accuracy hd
  refine ⟨K,Z,hK,hZ,?_⟩
  intro T j
  obtain ⟨B,q,h⟩ := H T j
  refine ⟨B,q,?_⟩
  intro ε₀ hp hu
  have hp' : 0 < log (1/ε₀) := log_pos ((lt_div_iff₀ hp).mpr (by linarith))
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  refine ⟨Z * (1 + log 2 / log (1/ε₀)), by positivity, ?_⟩
  intro L γ ε hL he he' hr h₀ h₁ b hb o ho hs R M μ err
  have hsuf : Sufficient Z (L*L) γ ε := by
    rcases hr with a | a | ⟨hle,a⟩
    · exact Or.inr a
    · exact Or.inl a
    · rw [mul_assoc] at a
      exact Or.inl ((mul_le_mul_of_nonneg_left (compare_threshold he hle hu) hZ.le).trans a)
  obtain ⟨_,_,_,_,_,_,ht,hm⟩ := h admissible L γ ε hL he he'.le hsuf h₀ h₁ b hb
  refine ⟨?_,?_,?_⟩
  · unfold err
    simp only [fun X => (OperationalCost.laws (o X) K M).2.1]
    exact (hm o ho hs).1
  · unfold err
    simp only [fun X => (OperationalCost.laws (o X) K M).2.1]
    exact (hm o ho hs).2
  · intro X s
    have htime : (R.2:ℝ) + ((o X).time K M s:ℝ) ≤
        40*(2/ε+1)^2 + B*(↑(L*L)+2/ε+1)^q := (ht X (o X) (hs X)).2 s
    have hrun : ((OperationalCost.run (o X) K M none s).2:ℝ) ≤
        3 * ((o X).time K M s:ℝ) := by
      exact_mod_cast (OperationalCost.run_simulates (o X) K M s).2
    linarith [Nat.cast_nonneg (α := ℝ) R.2]

/-- Legal inputs exist. This is an existence assertion in the manuscript's
oracle model, not a computation of a Haar-real gate from a finite string. -/
theorem inputs_exist (L d : ℕ) {γ ε : ℝ} (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (he : 0 < ε) (he' : ε < 1) :
    (∃ b : ℕ → Bool, Represents b ε) ∧
    ∃ o : Ensemble order L d → Service order L d, Service.Regular o ∧
      ∀ X, (o X).Model (embed X) γ 16 1 :=
  ⟨AccuracyInput.representable he.le he'.le, Service.exists_regular order L d h₀ h₁⟩

/-- No uniform domination of these two logarithms up to 1. This is only
about conversion of thresholds and is not a lower bound for sampling. -/
theorem no_uniform_conversion (A : ℝ) (hA : 0 < A) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ A * log (1/ε) < log (2/ε) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ht : 0 < log 2 / A := div_pos h₂ hA
  refine ⟨exp (-(log 2 / A)), exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  rw [log_div (by norm_num) (exp_pos _).ne', log_div (by norm_num) (exp_pos _).ne',
      log_exp, log_one, zero_sub, neg_neg, mul_div_cancel₀ _ hA.ne']
  linarith

/-- S1. The same pair of constants gives both the sharp and coarse bounds,
before and after fair filling, for every fixed cyclic order. -/
theorem both_bounds {d : ℕ} (hd : 550 ≤ d) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ {σ : ℕ → Fin 4}, DepthGeometry.Cyclic σ →
    ∀ (L w : ℕ) (γ : ℝ), 1 ≤ L → 1 ≤ w → w ≤ L/4 → ∀ (hγ : 0 ≤ γ) (hγ' : γ ≤ 1),
    let μ := productHaar (Index σ L d)
    let f := fun X => retainedTV σ L d w γ (embed X)
    let g := fun X => tv (noisyBorn (depolarizingChannel γ hγ hγ')
      (state σ L d (embed X))) (GroupAssembly.fillLaw w γ (1/2) (born σ L d (embed X)))
    let n : ℝ := ↑(L*L)
    let sharp := C * (n * exp (-c*w) + exp (-c*(n*γ)))
    let coarse := C * n^3 * (exp (-c*w) + exp (-c*(n*γ)))
    Integrable f μ ∧ Integrable g μ ∧
      ((∫ X, f X ∂μ) ≤ sharp ∧ (∫ X, g X ∂μ) ≤ sharp) ∧
      ((∫ X, f X ∂μ) ≤ coarse ∧ (∫ X, g X ∂μ) ≤ coarse) := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  refine ⟨C,c,hC,hc,?_⟩
  intro σ hσ L w γ hL _ hw hγ hγ' μ f g n sharp coarse
  obtain ⟨hf,h₁,hg,h₂⟩ := Article.average_of_scale (H hσ) L w γ hL hw hγ hγ'
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast Nat.mul_pos hL hL
  have hn' : n ≤ n^3 := le_self_pow₀ hn (by decide)
  have h : sharp ≤ coarse := by
    unfold sharp coarse
    rw [mul_assoc C (n^3), mul_add (n^3)]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact add_le_add (mul_le_mul_of_nonneg_right hn' (exp_pos _).le)
      (le_mul_of_one_le_left (exp_pos _).le (hn.trans hn'))
  exact ⟨hf,hg,⟨h₁,h₂⟩,h₁.trans h,h₂.trans h⟩

/-- The extra scaled-interval estimates in the arXiv SM, lines 2390–2395.
They can be checked directly even though the V2 shell proof uses a
different bound. Here 1/sqrt(x) is written as division by sqrt(x). -/
theorem scaled_interval {x : ℝ} (hx : 1 ≤ x) :
    1 - 1/x^2 ≤ 2*log x ∧
    4*log x/0.32 + 10000*(1-1/x^2)/(0.32*1317^2) ≤ 12.54*log x ∧
    (48.252 + 12.54*log x) / √x ≤ 48.252 := by
  have hp : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (by positivity : 0 < 1/x^2)
  rw [log_div one_ne_zero (by positivity), log_one, log_pow, Nat.cast_ofNat] at h
  have h1 : 1 - 1/x^2 ≤ 2*log x := by linarith
  refine ⟨h1,?_,?_⟩
  · calc
      _ ≤ 4*log x/0.32 + 10000*(2*log x)/(0.32*1317^2) := by
        exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by norm_num))
      _ = (4/0.32 + 20000/(0.32*1317^2))*log x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (log_nonneg hx)
  · have hs := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
    rw [log_sqrt hp.le] at hs
    apply (div_le_iff₀ (sqrt_pos_of_pos hp)).mpr
    linarith only [hs, one_le_sqrt.mpr hx]

open Paper.Sampler Finset

/-- SM 1508–1527. Sum the signed table over the erased coordinates
before taking the norm. The retained window B is held fixed. -/
noncomputable def after_loss {L : ℕ} (σ : ℕ → Fin 4) (d : ℕ)
    (W : Site L → Gate Qubit) (B Y : Finset (Site L)) (i : Site L)
    (E : Finset (Site L)) (X : Ensemble σ L d) : ℝ :=
  residualNorm (sumOut E (residualTable
    (bornProb (applyAllSingles W (state σ L d (embed X)))) B Y i))

theorem loss_identity {L : ℕ} (σ : ℕ → Fin 4) (d : ℕ)
    (W : Site L → Gate Qubit) {B Y : Finset (Site L)} (i : Site L)
    (hBY : Disjoint B Y) (E : Finset (Site L)) :
    (∫ X, after_loss σ d W B Y i E X ∂productHaar (Index σ L d)) =
      specialSpin σ L d W B (Y \ E) i := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun X => ?_
  let p := bornProb (applyAllSingles W (state σ L d (embed X)))
  have he : sumOut E (residualTable p B Y i) = residualTable p B (Y \ E) i :=
    funext fun b => funext fun y => sumOut_residualTable p B Y E i b y
  unfold after_loss
  rw [he]
  exact residualNorm_eq_prediction_diff (bornProb_nonneg _) (hBY.mono_right sdiff_subset) i

/-- SM 1540–1549. Average uniformly over a nonempty block independently
of the circuit. E may be empty or contain any prior losses outside V.
The contraction factor depends only on M and r. -/
theorem single_qubit {M : ℕ} (hM : 0 < M) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ (σ : ℕ → Fin 4) (L d : ℕ) (W : Site L → Gate Qubit)
      (B Y E V : Finset (Site L)) (i : Site L),
    DepthGeometry.Cyclic σ → 2 ≤ L → 4 ≤ d → Disjoint Y B → i ∉ Y →
    V ⊆ Y → E ⊆ Y \ V → 0 < V.card → V.card ≤ M →
    let μ := productHaar (Index σ L d)
    let loss := fun D => ∫ X, after_loss σ d W B Y i D X ∂μ
    (∑ v ∈ V, loss (insert v E)) / (V.card : ℝ) ≤
      (1-η) * loss E + η/r * loss (E ∪ V) := by
  obtain ⟨η,ha,hb,H⟩ := uniform_special_prior_loss hM hr hr'
  refine ⟨η,ha,hb,?_⟩
  intro σ L d W B Y E V i hσ hL hd hYB hi hV hE hv hm μ loss
  have hs : V ⊆ Y \ E := fun v h => mem_sdiff.mpr
    ⟨hV h, fun he => (mem_sdiff.mp (hE he)).2 h⟩
  have hh (D : Finset (Site L)) : loss D = specialSpin σ L d W B (Y \ D) i :=
    loss_identity σ d W i hYB.symm D
  simp only [hh]
  exact H σ L d W B Y E V i hσ hL hd hYB hi hs hv hm

end CoreReview
