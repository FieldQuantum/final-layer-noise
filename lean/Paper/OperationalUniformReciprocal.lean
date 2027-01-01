import Paper.OperationalUniformLimit

/-! # An explicit vanishing-rate counterexample for the broad reading of main 401

Choose n = 2(m+1), γ = 1/n and d = ceil(b log n). At every positive b,
including arbitrarily large ones, the mean TV of the fair-bit sampler
stays bounded below by exp(−2)/6. This tests the informal wording and
is consistent with the quantitative hypotheses in S8.
-/
set_option autoImplicit false

namespace Paper.OperationalUniform
open Filter Topology Real Paper.AllToAll
noncomputable section

/-- The reciprocal rate leaves a uniform lower bound at every positive depth. -/
theorem reciprocal_finite {n d : ℕ} (he : Even n) (hn : 2 ≤ n) (hd : 0 < d)
    (h₀ : 0 ≤ (n:ℝ)⁻¹) (h₁ : (n:ℝ)⁻¹ ≤ 1) :
    exp (-2) / 6 ≤ expectation d (noisyError (V := Fin n) h₀ h₁) ∧
    exp (-2) / 6 ≤ haarMean d (noisyError (V := Fin n) h₀ h₁) := by
  have hm : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hg : (n:ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hm
  have h := mean_exp_lower he hn hd h₀ h₁ hg
  rw [mul_inv_cancel₀ hp.ne',mul_one] at h
  rw [noisy_mean_eq]
  exact ⟨h,h⟩

/-- Consecutive admissible register sizes, starting at two. -/
def evenSize (m : ℕ) : ℕ := 2 * (m+1)

theorem evenSize_admissible (m : ℕ) : Even (evenSize m) ∧ 2 ≤ evenSize m := by
  unfold evenSize
  exact ⟨⟨m+1,by omega⟩,by omega⟩

theorem evenSize_tendsto : Tendsto evenSize atTop atTop :=
  tendsto_atTop_mono (fun m => by show m ≤ 2*(m+1); omega) tendsto_id

def reciprocal (m : ℕ) : Set.Icc (0:ℝ) 1 :=
  ⟨(evenSize m:ℝ)⁻¹,by positivity,inv_le_one_of_one_le₀ (by
    exact_mod_cast (show 1 ≤ evenSize m from le_trans (by decide) (evenSize_admissible m).2))⟩

theorem reciprocal_pos (m : ℕ) : 0 < (reciprocal m:ℝ) := by
  have h : 0 < evenSize m := le_trans (by decide) (evenSize_admissible m).2
  exact inv_pos.mpr (Nat.cast_pos.mpr h)

theorem reciprocal_tendsto : Tendsto (fun m => (reciprocal m:ℝ)) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp evenSize_tendsto).inv_tendsto_atTop

/-- The lower and upper logarithmic depth constants hold already at n=2. -/
theorem logDepth_theta {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 2 ≤ n) :
    0 < logDepth b n ∧ b * log n ≤ logDepth b n ∧
    (logDepth b n:ℝ) ≤ (b+2) * log n := by
  have ht : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_two_lower.trans (log_le_log (by norm_num) ht)
  obtain ⟨hl,hu⟩ := logDepth_bounds hb.le n
  exact ⟨Nat.cast_pos.mp ((mul_pos hb (by linarith : 0 < log n)).trans_le hl),hl,by linarith⟩

/-- The complete graph experiment draws an independent Haar gate tape
and independent perfect matchings. The depth has order log n while the
positive rate tends to zero and the expected replacement count is one. -/
theorem reciprocal_counterexample {b : ℝ} (hb : 0 < b) :
    Tendsto evenSize atTop atTop ∧
    Tendsto (fun m => (reciprocal m:ℝ)) atTop (𝓝 0) ∧
    (∀ m : ℕ, let n := evenSize m
      let d := logDepth b n
      Even n ∧ 2 ≤ n ∧ 0 < (reciprocal m:ℝ) ∧ (n:ℝ) * (reciprocal m:ℝ) = 1 ∧
      0 < d ∧ b * log n ≤ d ∧ (d:ℝ) ≤ (b+2) * log n ∧
      exp (-2) / 6 ≤ completeError n d (reciprocal m)) ∧
    ¬ Tendsto (fun m => completeError (evenSize m) (logDepth b (evenSize m)) (reciprocal m))
      atTop (𝓝 0) := by
  have h (m : ℕ) : exp (-2) / 6 ≤
      completeError (evenSize m) (logDepth b (evenSize m)) (reciprocal m) := by
    obtain ⟨he,hn⟩ := evenSize_admissible m
    exact (reciprocal_finite he hn (logDepth_theta hb hn).1
      (reciprocal m).property.1 (reciprocal m).property.2).2
  refine ⟨evenSize_tendsto,reciprocal_tendsto,?_,?_⟩
  · intro m n d
    obtain ⟨he,hn⟩ := evenSize_admissible m
    obtain ⟨hd,hl,hu⟩ := logDepth_theta hb hn
    have hp : (0:ℝ) < evenSize m := Nat.cast_pos.mpr (le_trans (by decide) hn)
    exact ⟨he,hn,reciprocal_pos m,mul_inv_cancel₀ hp.ne',hd,hl,hu,h m⟩
  · intro ht
    obtain ⟨m,hm⟩ := (ht.eventually_lt_const (show 0 < exp (-2) / 6 by positivity)).exists
    exact not_lt_of_ge (h m) hm

end
end Paper.OperationalUniform
