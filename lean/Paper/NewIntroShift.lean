import Paper.ReviewS8squareDecay
import Paper.FixedCount

/-!
# Conditional prediction after a fixed number of random omissions

This is the fixed-count version of the conditional-correlation assertion
in arXiv main line 178. A mask is uniform among all k-subsets, independent
of the gates. The discrepancy uses the ideal prefix law. A missing target
contributes zero, as in the reveal argument.
-/

set_option autoImplicit false
namespace Paper.NewIntro
open Finset Real Filter MeasureTheory FinalLayer
open Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.SpecialUnitary (embed productHaar SU4 measurable_embed)
open Paper.DepthGeometry (Cyclic)
open Paper.SquareFar (logWindow logWindow_short)
open Paper.ReviewS8square (maskShift mean_shift)
noncomputable section

variable {σ : ℕ → Fin 4} {L d w k : ℕ} {C c A : ℝ}

/-- Uniform mask average of the absolute spin-prediction difference. -/
def fixedShift (σ : ℕ → Fin 4) (d w k : ℕ) (i : Site L) (U : Index σ L d → SU4) : ℝ :=
  FixedCount.uniformMean k fun S : Finset (Site L) =>
    deltaSite (born σ L d (embed U)) (univ \ S) w i

private theorem measurable_fixed (σ : ℕ → Fin 4) (d w k : ℕ) (i : Site L) :
    Measurable (fixedShift σ d w k i) := by
  unfold fixedShift FixedCount.uniformMean
  refine Measurable.div_const (Finset.measurable_sum _ fun S _ => ?_) _
  unfold deltaSite
  by_cases h : i ∈ (univ \ S)
  · simp only [if_pos h]
    refine Finset.measurable_sum _ fun x _ =>
      ((born_continuous σ L d x).measurable.comp measurable_embed).mul ?_
    have hm (B : Finset (Site L)) :
        Measurable (fun U => condSpinOn (born σ L d (embed U)) B i x) :=
      (measurable_const.mul ((measurable_condFalseOn B i x).comp measurable_embed)).sub
        measurable_const
    exact continuous_abs.measurable.comp ((hm _).sub (hm _))
  · simp only [if_neg h]
    exact measurable_const

/-- Conditioning the mask on its size costs at most n+1. -/
theorem fixed_shift_bound (h : GroupAssembly.Scale σ d C c)
    (hL : 1 ≤ L) (hw : w ≤ L/4) (hk : k ≤ L*L) (i : Site L) :
    let μ := productHaar (Index σ L d)
    let f := fixedShift σ d w k i
    let n := (↑(L*L):ℝ)
    Integrable f μ ∧ 0 ≤ ∫ U, f U ∂μ ∧
      (∫ U, f U ∂μ) ≤ (n+1) * (4*C*(n*exp (-c*w)+exp (-c*k))) := by
  intro μ f n
  let γ := (k:ℝ)/n
  have hn : 0 < n := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  have hp : 0 ≤ γ := by unfold γ; positivity
  have hp' : γ ≤ 1 := (div_le_one hn).mpr (by unfold n; exact_mod_cast hk)
  have he : n*γ = k := mul_div_cancel₀ _ hn.ne'
  have hpoint (U : Index σ L d → SU4) : 0 ≤ f U ∧
      f U ≤ (n+1)*maskShift σ d w γ i U := by
    have hs (S : Finset (Site L)) :
        0 ≤ deltaSite (born σ L d (embed U)) (univ \ S) w i := by
      unfold deltaSite
      split
      · exact sum_nonneg fun x _ => mul_nonneg (born_nonneg σ L d (embed U) x) (abs_nonneg _)
      · exact le_rfl
    exact ⟨div_nonneg (sum_nonneg fun S _ => hs S) (Nat.cast_nonneg _),
      FixedCount.condition_on_count (by simp [Site]) hp hp' hk he hs⟩
  obtain ⟨hi,_,hb⟩ := mean_shift h hL hw hp hp' i
  have hg := hi.const_mul (n+1)
  have hf : Integrable f μ := by
    refine Integrable.mono' hg (measurable_fixed σ d w k i).aestronglyMeasurable ?_
    exact ae_of_all _ fun U => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpoint U).1]
      exact (hpoint U).2
  refine ⟨hf,integral_nonneg fun U => (hpoint U).1,?_⟩
  have hle := integral_mono hf hg (fun U => (hpoint U).2)
  rw [integral_const_mul] at hle
  rw [← he]
  exact hle.trans (mul_le_mul_of_nonneg_left hb (by positivity))

private theorem cubic_tail {n x : ℝ} (hc : 0 < c) (hA : 3/c ≤ A)
    (hn : 1 ≤ n) (hx : A*log n ≤ x) : exp (-c*x) ≤ n⁻¹^3 := by
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hA) (log_nonneg hn)
  have hg := mul_le_mul_of_nonneg_left hx hc.le
  calc
    exp (-c*x) ≤ exp (↑(3:ℕ)*(-log n)) := by rw [exp_le_exp]; push_cast; linarith
    _ = n⁻¹^3 := by rw [exp_nat_mul,exp_neg,exp_log (zero_lt_one.trans_le hn)]

private theorem cost {n : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hA : 3/c ≤ A)
    (hn : 1 ≤ n) (hw : A*log n ≤ w) (hk : A*log n ≤ k) :
    (n+1) * (4*C*(n*exp (-c*w)+exp (-c*k))) ≤ 16*C/n := by
  have hp := zero_lt_one.trans_le hn
  have hp' := zero_lt_one.trans_le hC
  have hl : n+1 ≤ 2*n := by linarith
  calc
    _ ≤ (n+1) * (4*C*(n*n⁻¹^3+n⁻¹^3)) := by
      gcongr
      · exact cubic_tail hc hA hn hw
      · exact cubic_tail hc hA hn hk
    _ = (n+1) * (4*C*((n+1)*n⁻¹^3)) := by ring
    _ ≤ (2*n) * (4*C*((2*n)*n⁻¹^3)) := by gcongr
    _ = 16*C/n := by field_simp; ring

/-- For a logarithmic window w, any fixed number of uniformly chosen
omissions k ≥ w suffices. In particular k = w is allowed, with a vanishing
fraction of missing outcomes and O(1/n) mean spin-prediction discrepancy. -/
theorem fixed_shift_decay (hd : 550 ≤ d) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ᶠ L : ℕ in atTop, let w := logWindow A L
      let n := (↑(L*L):ℝ)
      w ≤ L/4 ∧ (w:ℝ)/n ≤ (L:ℝ)⁻¹ ∧
      ∀ {σ : ℕ → Fin 4}, Cyclic σ → ∀ k, w ≤ k → k ≤ L*L → ∀ i : Site L,
        let μ := productHaar (Index σ L d)
        let f := fixedShift σ d w k i
        Integrable f μ ∧ 0 ≤ ∫ U, f U ∂μ ∧ (∫ U, f U ∂μ) ≤ B/n := by
  obtain ⟨C,c,hC,hc,H⟩ := LiteralScale.uniform_scale hd
  have hA : 0 < 3/c := by positivity
  have hp' := zero_lt_one.trans_le hC
  refine ⟨3/c,16*C,hA,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,logWindow_short hA.le] with L hL hw
  intro w n
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Nat.mul_pos hL hL
  have hw' : w ≤ L/4 := hw
  refine ⟨hw',?_,?_⟩
  · have hp : (0:ℝ) < L := Nat.cast_pos.mpr hL
    rw [div_le_iff₀ (zero_lt_one.trans_le hn),show n = (L:ℝ)*L by unfold n; rw [Nat.cast_mul],
      ← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    exact_mod_cast (show w ≤ L by omega)
  intro σ hσ k hk hk' i μ f
  obtain ⟨hi,hnn,hb⟩ := fixed_shift_bound (H hσ) hL hw' hk' i
  have hl : (3/c)*log n ≤ w := Nat.le_ceil _
  exact ⟨hi,hnn,hb.trans (cost hC hc le_rfl hn hl (hl.trans (Nat.cast_le.mpr hk)))⟩

end
end Paper.NewIntro
