import Paper.Seeded.TheoremTwo

/-!
# Strong error bound uniform in the numerical rule

The local rule may use a different approximation on either side of a
rounding boundary. Only its window law needs to be measurable. Residual
tables and prefix weights use the original U(4) circuit.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnMean
open Real Finset MeasureTheory FinalLayer
open Paper.Seeded.Circuit Paper.HaarMeasure Paper.Seeded.Sampler Paper.Seeded.SingleSiteConcrete
open Paper.Seeded.FinitePrecision Paper.Seeded.CoarseGrid Paper.Seeded.AdaptiveWindow
open Paper.Seeded.BandGeometry Paper.Seeded.BandChain Paper.Seeded.BandSum Paper.Seeded.BandAccuracy

noncomputable section
variable {L d w b : ℕ} {ε γ K : ℝ}

abbrev Rules (L d : ℕ) := Gates L d → WindowRule L

def risk (γ : ℝ) (w : ℕ) (R : Rules L d) (U : Gates L d) : ℝ :=
  ∑ S : Finset (Site L), maskWeight γ S *
    tv (marginalDist (circuitBorn L d U) (univ \ S)) ((R U).law (univ \ S) w)

structure Good (R : Rules L d) (w b : ℕ) : Prop where
  measurable (T : Finset (Site L)) (z : ↥T → Bool) : Measurable fun U => (R U).law T w z
  local_error (U : Gates L d) : LocalAccuracy (circuitBorn L d U) (R U) (L*L+b) b

variable {R : Rules L d}

theorem integrable (h : Good R w b) (γ : ℝ) :
    Integrable (risk γ w R) (circuitHaar (Fin (circuitEdges L d).length)) :=
  integrable_finset_sum _ fun S _ =>
    (integrable_rule_tv (univ \ S) w R (h.measurable _)).const_mul (maskWeight γ S)

theorem fixed_bound (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T : Finset (Site L)) (w : ℕ) {ε : ℝ} (he : 0 < ε)
    (h : Good R w (coinBits (L*L) ε)) :
    (∫ U, tv (marginalDist (circuitBorn L d U) T) ((R U).law T w)
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
    (∑ i ∈ T, (meanResidual L d (T ∩ blockPrefix d w i) (T ∩ earlier d w (bandRow d i)) i +
               meanResidual L d (retainedWindow T w i) ((T ∩ rowPrefix d w i) \ retainedWindow T w i) i)) / 2 +
      ε / 2 := by
  have hL : 1 ≤ L := hN.trans (Nat.div_le_self _ _)
  have hn : 0 < L * L := Nat.mul_pos hL hL
  have hb (i : Site L) := integrable_residualNorm (d := d)
    (T ∩ blockPrefix d w i) (T ∩ earlier d w (bandRow d i)) i
  have hr (i : Site L) := integrable_residualNorm (d := d)
    (retainedWindow T w i) ((T ∩ rowPrefix d w i) \ retainedWindow T w i) i
  have hi := (integrable_finset_sum T fun i _ => (hb i).add (hr i)).div_const 2
  refine (integral_mono (integrable_rule_tv T w R (h.measurable T))
    (hi.add (integrable_const (ε / 2))) (fun U => ?_)).trans_eq ?_
  · have hq := h.local_error U
    have hnn := circuitBorn_nonneg L d U
    have ht := rounded_bound hnn (circuitBorn_sum L d U) hd hN hq T w
    simp_rw [blockGap_residual hnn hd hN, rowGap_residual hnn hd hN] at ht
    exact ht.trans (add_le_add le_rfl (dyadic_budget hn he))
  · rw [integral_add' hi (integrable_const (ε / 2)), integral_div,
      integral_finset_sum _ fun i _ => (hb i).add (hr i)]
    congr 1
    · congr 1
      exact sum_congr rfl fun i _ => integral_add (hb i) (hr i)
    · simp

theorem short_bound {c C : ℝ} (hd : 1 ≤ d) (hc : 0 < c) (ha : TheoremTwo.ComparisonBound d c C)
    (hL : 2 ≤ L) (hw : w ≤ L / 4) (he : 0 < ε) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : Good R w (coinBits (L*L) ε)) :
    (∫ U, risk γ w R U
      ∂circuitHaar (Fin (circuitEdges L d).length)) ≤
      max C (exp (c * ↑(12 * D d))) *
        (↑(L*L) * exp (-c*w) + exp (-c*(↑(L*L)*γ))) + ε/2 := by
  rw [← sub_le_iff_le_add]
  have ht : (∫ U, risk γ w R U ∂circuitHaar (Fin (circuitEdges L d).length)) - ε/2 ≤ 1 := by
    refine (sub_le_self _ (half_pos he).le).trans
      ((integral_mono (integrable h γ) (integrable_const (1:ℝ))
        (fun U => rule_le_one L d w U (R U) hg hg')).trans_eq ?_)
    simp
  rcases le_or_gt (12 * D d) L with hbig | hs
  · have hN := blocks_pos hd hbig
    refine (ha L w γ _ hL hbig hw hg hg' ht ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    intro g hb r hr
    rw [sub_le_iff_le_add]
    unfold risk
    rw [integral_finset_sum _ fun S _ =>
      (integrable_rule_tv (univ \ S) w R (h.measurable _)).const_mul _]
    simp_rw [integral_const_mul]
    exact mask_sum w hg hg' g hb r hr _ (ε/2) (fun S => fixed_bound hd hN _ w he h)
  · exact ht.trans (TheoremTwo.small_grid hc hL hs hw γ)

theorem full_bound (hL : 2 ≤ L) (he : 0 < ε) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : Good R L (coinBits (L*L) ε)) :
    (∫ U, risk γ L R U ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε/2 := by
  refine (integral_mono (integrable h γ) (integrable_const (ε/2)) (fun U => ?_)).trans_eq (by simp)
  have hwin (s : Site L) : windowOf L s = pastOf s := by
    apply filter_true_of_mem
    intro j _
    have := s.1.2
    omega
  calc
    _ ≤ ∑ S : Finset (Site L), maskWeight γ S * (ε/2) := by
      refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (pow_nonneg hg _) (pow_nonneg (sub_nonneg.mpr hg') _))
      have ht := tv_of_local (circuitBorn_nonneg L d U) (circuitBorn_sum L d U)
        (h.local_error U) (univ \ S) L
      simp [deltaSite,retainedWindow,hwin] at ht
      exact ht.trans (by simpa using dyadic_budget (show 0 < L*L by nlinarith) he)
    _ = _ := by rw [← sum_mul, ← powerset_univ, mask_normalized, one_mul]

/-- K is chosen before L, tolerance, rate and numerical rule. -/
def Ready (d : ℕ) (K : ℝ) : Prop :=
  ∀ (L : ℕ) (ε γ : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
    K * log (2/ε) ≤ ↑(L*L) * γ →
    let w := window L (K * log (2 * ↑(L*L) / ε))
    let b := coinBits (L*L) (ε/2)
    ∀ R : Rules L d, Good R w b →
    (∫ U, risk γ w R U ∂circuitHaar (Fin (circuitEdges L d).length)) ≤ ε/2 + ε/4

/-- Round the depth constant upward in units of 1 / log 2.
This lets the algorithm choose an integer window without a real logarithm. -/
theorem ready :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ t : ℕ, 0 < (t : ℝ) / log 2 ∧ Ready d (t / log 2) := by
  obtain ⟨d₀,h₀,h⟩ := BandColumns.condCovOn_max
  refine ⟨d₀,h₀,?_⟩
  intro d hd
  obtain ⟨c,C,hc,hC,ha⟩ := TheoremTwo.comparison (h d hd) (by omega)
  let A := max C (exp (c * ↑(12 * D d)))
  have hA : 0 < A := hC.trans_le (le_max_left _ _)
  let t := ⌈scale c A * log 2⌉₊
  have hK : scale c A ≤ (t : ℝ) / log 2 :=
    (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr (Nat.le_ceil _)
  refine ⟨t, (scale_pos hc A).trans_le hK, ?_⟩
  intro L ε γ hL he he' hg hg' hμ w b
  unfold w window
  split
  · rename_i hw
    intro R hR
    have hn : (1:ℝ) ≤ ↑(L*L) := by exact_mod_cast (show 1 ≤ L*L by nlinarith)
    have h₁ : 0 ≤ log (2*↑(L*L)/ε) := log_nonneg ((le_div_iff₀ he).mpr (by linarith))
    have h₂ : 0 ≤ log (2/ε) := log_nonneg ((le_div_iff₀ he).mpr (by linarith))
    have hw' := (mul_le_mul_of_nonneg_right hK h₁).trans (Nat.le_ceil _)
    have hμ' := (mul_le_mul_of_nonneg_right hK h₂).trans hμ
    exact (short_bound (by omega) hc ha hL hw (half_pos he) hg hg' hR).trans
      (add_le_add (refined_budget hc hA hn he he' hw' hμ') (by linarith))
  · intro R hR
    exact (full_bound hL (half_pos he) hg hg' hR).trans (by linarith)

end
end Paper.Seeded.ColumnMean
