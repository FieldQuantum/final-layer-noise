import Paper.ReviewMaskavgLoss
import Paper.ReviewTensorHistory

/-!
# S4. Rare whole blocks and the exact retained history

The cardinality exponent may vary with the size. The upper half of the
stated logarithmic scaling suffices. The retained window consists of
physical rows, including the current row prefix.
-/
set_option autoImplicit false
namespace Paper.NewSingle
open Finset FinalLayer Paper.Sampler Paper.Circuit Paper.ReviewMaskavg
open Filter Topology Asymptotics
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype V] {γ : ℝ}
  {F : Finset I} {U : I → Finset V}

theorem whole_loss {b : ℕ} (hb : 2 ≤ b) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hd : Set.PairwiseDisjoint ↑F U) (hu : ∀ i ∈ F, b ≤ (U i).card) :
    (∑ S : Finset V, if ∃ i ∈ F, U i ⊆ S then maskWeight γ S else 0) ≤
      Fintype.card V * γ^b := by
  have hm (S : Finset V) : 0 ≤ maskWeight γ S :=
    mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _)
  have ht : F.card ≤ Fintype.card V := by
    have hle := card_le_univ (F.biUnion U)
    rw [card_biUnion hd] at hle
    exact (show F.card ≤ ∑ i ∈ F, (U i).card by
      simpa using sum_le_sum (s := F) (f := fun _ => 1) (g := fun i => (U i).card)
        (fun i hi => (show 1 ≤ (U i).card from (by decide : 1 ≤ 2).trans (hb.trans (hu i hi))))).trans hle
  calc
    _ ≤ ∑ S : Finset V, ∑ i ∈ F, if U i ⊆ S then maskWeight γ S else 0 := by
      refine sum_le_sum fun S _ => ?_
      split
      · next h =>
          obtain ⟨i,hi,hs⟩ := h
          exact (show maskWeight γ S = if U i ⊆ S then maskWeight γ S else 0 by
            rw [if_pos hs]).trans_le (single_le_sum
              (f := fun j => if U j ⊆ S then maskWeight γ S else 0)
              (fun _ _ => ite_nonneg (hm S) le_rfl) hi)
      · exact sum_nonneg (fun _ _ => ite_nonneg (hm S) le_rfl)
    _ = ∑ i ∈ F, γ ^ (U i).card := by rw [sum_comm]; simp_rw [block_mass]
    _ ≤ ∑ _i ∈ F, γ ^ b := sum_le_sum fun i hi => pow_le_pow_of_le_one h₀ h₁ (hu i hi)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (pow_nonneg h₀ _)

/-- SM 1503. The upper bound itself tends to zero, even when b varies. -/
theorem whole_loss_limit {g : ℕ → ℝ} {B : ℕ → ℕ}
    (hg : g =O[atTop] (fun n : ℕ => Real.log n / (n : ℝ)))
    (h₀ : ∀ᶠ n in atTop, 0 ≤ g n) (h₁ : ∀ᶠ n in atTop, g n ≤ 1)
    (hb : ∀ᶠ n in atTop, 2 ≤ B n) :
    Tendsto (fun n : ℕ => n * g n ^ B n) atTop (𝓝 (0:ℝ)) := by
  obtain ⟨K,_,hbound⟩ := hg.exists_pos
  have hs : Tendsto (fun n : ℕ => K^2 * ((Real.log n)^2 / (n : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (K^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [h₀] with n hn using mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hn _)
  filter_upwards [h₀,h₁,hb,hbound.bound,eventually_ge_atTop 1] with n hn hn' hbn h hN
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hN
  have hnp : (0:ℝ) < n := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg hn,
    abs_of_nonneg (div_nonneg (Real.log_nonneg hn₁) hnp.le)] at h
  calc
    _ ≤ (n:ℝ) * (K*(Real.log n/n))^2 := mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one hn hn' hbn).trans (pow_le_pow_left₀ hn h _)) hnp.le
    _ = K^2 * ((Real.log n)^2 / (n : ℝ)) := by field_simp; ring

variable {L : ℕ} {i : Site L}

/-- This recovers precisely the spin error for the actual mask,
including zero-mass words. -/
theorem retained_table (p : (Site L → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (S : Finset (Site L)) (hi : i ∉ S) (w : ℕ) :
    let T := univ \ S
    let B := retainedWindow T w i
    let Y := oldOf w i
    Y \ (S ∩ Y) = retainedOld T w i ∧ Disjoint B Y ∧
      residualNorm (sumOut (S ∩ Y) (residualTable p B Y i)) = deltaSite p T w i ∧
      residualNorm (sumOut (S ∩ Y) (Empirical.bitResidual p B Y i)) = deltaSite p T w i / 2 := by
  intro T B Y
  have hC : Y \ (S ∩ Y) = retainedOld T w i := by
    ext j
    simp [retainedOld,Y,T]
    tauto
  have hBY : Disjoint B Y := disjoint_left.mpr fun _ hB hY =>
    (mem_sdiff.mp hY).2 (mem_inter.mp hB).2
  refine ⟨hC,hBY,?_⟩
  rw [Empirical.bit_projection, BlockDeletion.sumOut_eq_spin hp hBY, hC,
    (show B ∪ retainedOld T w i = T ∩ pastOf i from (ReviewTensor.history_partition T w i).1),
    deltaSite, if_pos (show i ∈ T by simp [T,hi])]
  exact ⟨rfl,rfl⟩

end
end Paper.NewSingle
