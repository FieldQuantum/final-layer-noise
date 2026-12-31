import Paper.ArticleLoss

/-!
# Threshold and larger erasure counts in the arXiv main text

At inverse-power error, the sufficient rate gives a logarithmic mean at
equality. The threshold is a lower bound on the rate. Even a vanishing rate
can satisfy it and yield a mean that is not logarithmically bounded.
-/
set_option autoImplicit false
namespace Paper.NewMain

open Real Filter Topology Asymptotics FinalLayer
open Paper.Circuit Paper.DepthGeometry
noncomputable section

variable {L d : ℕ} {a : ℝ}

private theorem power_log {n : ℝ} (hn : 0 < n) (a : ℝ) :
    log (n / n ^ (-a)) = (1 + a) * log n := by
  rw [log_div hn.ne' (rpow_pos_of_pos hn _).ne', log_rpow hn]
  ring

/-- Both the inequality and its boundary have direct interpretations
in the independent-mask experiment. -/
theorem threshold_count (hL : 1 ≤ L) (Z a γ : ℝ) :
    let n := (↑(L * L) : ℝ)
    let ε := n ^ (-a)
    let mean := ∑ S : Finset (Site L), maskWeight γ S * (S.card : ℝ)
    (Z * log (n / ε) / n ≤ γ ↔ Z * (1 + a) * log n ≤ mean) ∧
    (Z * log (n / ε) / n = γ ↔ Z * (1 + a) * log n = mean) := by
  intro n ε mean
  have hn : 0 < n := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
  have he : mean = γ * n := by
    unfold mean n
    rw [OracleInput.mask_mean, show Fintype.card (Site L) = L*L by simp [Site], mul_comm]
  unfold ε
  rw [div_le_iff₀ hn, div_eq_iff hn.ne', power_log hn, he, mul_assoc Z]
  exact ⟨Iff.rfl,Iff.rfl⟩

private theorem rate_mean (hL : 1 ≤ L) :
    (∑ S : Finset (Site L), maskWeight (L : ℝ)⁻¹ S * (S.card : ℝ)) = L := by
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [OracleInput.mask_mean, show Fintype.card (Site L) = L*L by simp [Site],
    Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

private theorem beats_log (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, B * log (↑(L*L) : ℝ) < L := by
  filter_upwards [eventually_ge_atTop 1,
    (SquareFar.logRate_zero (B*2)).eventually_lt_const zero_lt_one] with L hL h
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hx := (div_lt_iff₀ hp).mp h
  rw [Nat.cast_mul, log_mul hp.ne' hp.ne']
  linarith

/-- At rate 1/L the expected number of replacements on the square is L. -/
theorem not_logarithmic (ha : 0 < a) :
    ¬ (fun L : ℕ => ∑ S : Finset (Site L), maskWeight (L : ℝ)⁻¹ S * (S.card : ℝ))
      =O[atTop] (fun L : ℕ => (1+a) * log (↑(L*L) : ℝ)) := by
  intro h
  obtain ⟨B,hB⟩ := isBigO_iff.mp h
  obtain ⟨L, ⟨hL,hbound⟩,hlarge⟩ :=
    (((eventually_ge_atTop 1).and hB).and (beats_log (B*(1+a)))).exists
  have hn : (1 : ℝ) ≤ ↑(L * L) := by exact_mod_cast Nat.mul_pos hL hL
  rw [rate_mean hL, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (mul_nonneg (by positivity) (log_nonneg hn)), ← mul_assoc] at hbound
  exact (not_lt_of_ge hbound) hlarge

/-- The counterexample satisfies the threshold and has the actual mean-TV
guarantee of the finite-precision program. The same depth constants work for
every fixed positive exponent and every cyclic schedule. -/
theorem above_threshold (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧
      (∀ {σ : ℕ → Fin 4}, Cyclic σ → CyclePrecision.OracleGuarantee σ d K Z) ∧
      ∀ a : ℝ, 0 < a →
        Tendsto (fun L : ℕ => (L : ℝ)⁻¹) atTop (𝓝 0) ∧
        (¬ (fun L : ℕ => ∑ S : Finset (Site L), maskWeight (L : ℝ)⁻¹ S * (S.card : ℝ))
          =O[atTop] (fun L : ℕ => (1+a) * log (↑(L*L) : ℝ))) ∧
        ∀ᶠ L : ℕ in atTop,
          let n := (↑(L*L) : ℝ)
          let ε := n ^ (-a)
          let γ := (L : ℝ)⁻¹
          0 < ε ∧ ε < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ Z * log (n/ε) / n ≤ γ ∧
          (∑ S : Finset (Site L), maskWeight γ S * (S.card : ℝ)) = L ∧
          ∀ {σ : ℕ → Fin 4}, Cyclic σ → Article.Witnessed σ L d K γ ε := by
  obtain ⟨K,Z,hK,hZ,H⟩ := Article.main hd
  refine ⟨K,Z,hK,hZ,H,fun a ha =>
    ⟨tendsto_natCast_atTop_atTop.inv_tendsto_atTop, not_logarithmic ha, ?_⟩⟩
  filter_upwards [eventually_ge_atTop 2, beats_log (Z*(1+a))] with L hL hl
  intro n ε γ
  have h₁ : 1 ≤ L := by omega
  have hn : 1 < n := by
    unfold n
    exact_mod_cast (show 1 < L * L by nlinarith)
  have he : 0 < ε := rpow_pos_of_pos (zero_lt_one.trans hn) _
  have he' : ε < 1 := rpow_lt_one_of_one_lt_of_neg hn (neg_neg_of_pos ha)
  have hg : 0 < γ := inv_pos.mpr (Nat.cast_pos.mpr h₁)
  have hg' : γ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast h₁)
  have ht : Z * log (n/ε) / n ≤ γ :=
    (threshold_count h₁ Z a γ).1.mpr ((rate_mean h₁).symm ▸ hl.le)
  exact ⟨he,he',hg,hg',ht,rate_mean h₁,
    fun {_} hσ => Article.witness (H hσ) h₁ he he'.le hg.le hg' (Or.inr ht)⟩

end
end Paper.NewMain
