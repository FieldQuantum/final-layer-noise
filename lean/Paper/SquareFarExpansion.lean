import Paper.SquareFarProduct

/-!
# Exact mask formulas in S1 and S5

For a fixed mask the fill kernel preserves the total variation distance.
Restricting to retained coordinates gives its stochastic left inverse.
-/

set_option autoImplicit false
namespace Paper.SquareFar
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.ChannelsConcrete
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem push_fill_explicit (q : ℝ) (S : Finset V)
    (p : (↥(univ \ S) → Bool) → ℝ) (x : V → Bool) :
    push p (fillKernel q S) x =
      p (Paper.Sampler.restrict (univ \ S) x) * ∏ v ∈ S, bit q (x v) := by
  have he (z : ↥(univ \ S) → Bool) :
      agreeOn (univ \ S) (pad (univ \ S) z) x ↔ Paper.Sampler.restrict (univ \ S) x = z := by
    rw [agreeOn_pad_iff Subset.rfl]
    exact funext_iff.symm
  unfold push fillKernel
  simp only [he]
  rw [sum_eq_single (Paper.Sampler.restrict (univ \ S) x)]
  · simp
  · intro z _ h
    simp [Ne.symm h]
  · exact fun h => (h (mem_univ _)).elim

theorem retained_eq_marginal (p : (V → Bool) → ℝ) (S : Finset V) (x : V → Bool) :
    retained p S x =
      marginalDist p (univ \ S) (Paper.Sampler.restrict (univ \ S) x) := by
  have h := push_marginalDist_fillKernel p (1/2) S x
  rw [push_fill_explicit] at h
  have hbit (b : Bool) : bit (1/2) b = 1/2 := by cases b <;> norm_num [bit]
  simp only [hbit, prod_const] at h
  exact mul_right_cancel₀ (by positivity : (1/2:ℝ)^S.card ≠ 0) h.symm

theorem mask_expansion_depol {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (ψ : State V) (x : V → Bool) :
    noisyBorn (depolarizingChannel γ h0 h1) ψ x =
      ∑ S : Finset V, γ ^ S.card * (1-γ) ^ (Fintype.card V - S.card) *
        marginalDist (bornProb ψ) (univ \ S) (Paper.Sampler.restrict (univ \ S) x) *
          (1/2 : ℝ) ^ S.card := by
  rw [noisyBorn_depolarizing, depol_mask_mixture, push]
  refine sum_congr rfl fun S _ => ?_
  have hbit (b : Bool) : bit (1/2) b = 1/2 := by cases b <;> norm_num [bit]
  rw [push_fill_explicit, maskWeight, card_sdiff (subset_univ S), card_univ]
  simp only [hbit, prod_const, mul_assoc]

theorem mask_expansion_channel (N : QubitChannel) (ψ : State V) (x : V → Bool) :
    noisyBorn N ψ x =
      ∑ S : Finset V, gammaEff N ^ S.card * (1-gammaEff N) ^ (Fintype.card V - S.card) *
        marginalDist (bornProb (applyAllSingles (fun _ => eigenUnitary N) ψ))
          (univ \ S) (Paper.Sampler.restrict (univ \ S) x) * ∏ i ∈ S, bit (fillBias N) (x i) := by
  rw [noisyBorn_eq_mask_mixture, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [retained_eq_marginal, maskWeight, card_sdiff (subset_univ S), card_univ]

theorem marginal_fill {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (S : Finset V)
    (p : (↥(univ \ S) → Bool) → ℝ) :
    marginalDist (push p (fillKernel q S)) (univ \ S) = p := by
  funext z
  rw [marginal_push, push]
  have he (x : V → Bool) :
      agreeOn (univ \ S) (pad (univ \ S) z) x ↔ Paper.Sampler.restrict (univ \ S) x = z := by
    rw [agreeOn_pad_iff Subset.rfl]
    exact funext_iff.symm
  calc
    _ = ∑ x, p z * fillKernel q S z x := by
      refine sum_congr rfl fun x _ => ?_
      simp only [push_fill_explicit, fillKernel, he]
      by_cases h : Paper.Sampler.restrict (univ \ S) x = z <;> simp [h]
    _ = _ := by rw [← mul_sum, (fillKernel_stochastic hq hq' S).2 z, mul_one]

theorem tv_fill_eq {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (S : Finset V)
    (p r : (↥(univ \ S) → Bool) → ℝ) :
    tv (push p (fillKernel q S)) (push r (fillKernel q S)) = tv p r := by
  refine le_antisymm (tv_push p r (fillKernel_stochastic hq hq' S)) ?_
  have h := marginal_tv (push p (fillKernel q S)) (push r (fillKernel q S)) (univ \ S)
  rwa [marginal_fill hq hq', marginal_fill hq hq'] at h

end
end Paper.SquareFar
