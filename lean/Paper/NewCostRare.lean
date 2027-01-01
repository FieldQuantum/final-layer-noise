import Paper.ReviewMaskavgLoss

/-!
# SM 222. Why losing a whole block is rare at logarithmic mean loss

The estimate is uniform in disjoint block families, even if they change
with L. It suffices that every counted block has at least two sites.
Only the upper rate bound is needed. The statement is about the original
mask, with no conditioning on the identity of the last retained site.
-/

set_option autoImplicit false
namespace Paper.NewCost
open Finset Real Filter Topology FinalLayer Paper.Circuit
noncomputable section

theorem whole_unlikely {I : ℕ → Type} (F : ∀ L, Finset (I L))
    (U : ∀ L, I L → Finset (Site L))
    {γ : ℕ → ℝ} {K : ℝ}
    (hr : ∀ᶠ L in atTop, 0 ≤ γ L ∧ γ L ≤ 1 ∧
      γ L ≤ K * log (↑(L*L) : ℝ) / ↑(L*L))
    (hb : ∀ᶠ L in atTop, Set.PairwiseDisjoint ↑(F L) (U L) ∧
      ∀ i ∈ F L, 2 ≤ (U L i).card) :
    Tendsto (fun L => ∑ S : Finset (Site L),
      if ∃ i ∈ F L, U L i ⊆ S then maskWeight (γ L) S else 0) atTop (𝓝 0) := by
  have hs : Tendsto (fun L : ℕ => L*L) atTop atTop := by
    simpa only [sq] using (tendsto_pow_atTop (by decide : 2 ≠ 0) :
      Tendsto (fun L : ℕ => L^2) atTop atTop)
  have hn : Tendsto (fun L : ℕ => (↑(L*L) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have hu : Tendsto (fun L : ℕ =>
      K^2 * ((log (↑(L*L) : ℝ))^2 / (↑(L*L) : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hn).const_mul (K^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hr] with L h
    exact sum_nonneg fun S _ => ite_nonneg
      (mul_nonneg (pow_nonneg h.1 _) (pow_nonneg (sub_nonneg.mpr h.2.1) _)) le_rfl
  · filter_upwards [hr,hb,eventually_ge_atTop 1] with L h b hL
    have he := ReviewMaskavg.whole_loss h.1 h.2.1 b.1 b.2
    rw [show Fintype.card (Site L) = L*L by simp [Site]] at he
    have hp : (0:ℝ) < ↑(L*L) := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
    refine he.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2.2 2) hp.le).trans_eq ?_)
    field_simp
    ring

end
end Paper.NewCost
