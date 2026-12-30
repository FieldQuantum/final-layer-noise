import Paper.AllToAll

/-! # Intermediate TV and collision identities in S8

These formulas display separately the steps before mixing masks and
after averaging over circuits. They include the retained-set and
full-register cases, with the same probability law as the proposition. -/
set_option autoImplicit false

namespace Paper.AllToAll
open Finset Real FinalLayer Paper.Circuit Paper.Sampler Paper.ChannelsConcrete
open Paper.SquareFar (uniform)
noncomputable section

section Flags
variable {V : Type} [DecidableEq V] [Fintype V]

/-- The law of the n independent fair output bits. -/
theorem fair_seed (x : V → Bool) :
    ((univ.filter (fun r : V → Bool => r = x)).card : ℝ) / Fintype.card (V → Bool) =
      uniform V x := by
  have hs : univ.filter (fun r : V → Bool => r = x) = {x} := by ext; simp
  simp [hs,uniform,Fintype.card_fun]

theorem mask_product (γ : ℝ) (f : V → Bool → ℝ) :
    (∑ S : Finset V, maskWeight γ S * ∏ i, f i (decide (i ∈ S))) =
      ∏ i, (γ * f i true + (1-γ) * f i false) := by
  rw [prod_add,powerset_univ]
  apply sum_congr rfl
  intro S _
  have h : (∏ i, f i (decide (i ∈ S))) =
      (∏ i ∈ univ \ S, f i false) * ∏ i ∈ S, f i true := by
    rw [← prod_sdiff (subset_univ S)]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [(mem_sdiff.mp hi).2]
    exact prod_congr rfl fun i hi => by simp [hi]
  rw [h,maskWeight,prod_mul_distrib,prod_mul_distrib,prod_const,prod_const]
  ring

theorem mask_indicator (γ : ℝ) (i : V) :
    (∑ S : Finset V, maskWeight γ S * (if i ∈ S then 1/2 else 1)) = (1-γ) + γ/2 := by
  let f (j : V) (b : Bool) : ℝ := if j = i ∧ b then 1/2 else 1
  have h (S : Finset V) : (∏ j, f j (decide (j ∈ S))) = if i ∈ S then 1/2 else 1 := by
    rw [prod_eq_single_of_mem i (mem_univ i)]
    · simp [f]
    intro j _ hji
    simp [f,hji]
  have he := mask_product γ f
  simp_rw [h] at he
  rw [he,prod_eq_single_of_mem i (mem_univ i)]
  · simp [f]; ring
  intro j _ hji
  simp [f,hji]

theorem mask_factorization (γ : ℝ) :
    (∑ S : Finset V, maskWeight γ S * (1/2 : ℝ)^S.card) =
      ∏ i : V, ∑ S : Finset V, maskWeight γ S * (if i ∈ S then 1/2 else 1) := by
  simp_rw [mask_indicator,mask_half_moment,prod_const,card_univ]
  congr 1
  ring

theorem mask_tv_chain {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (p : (V → Bool) → ℝ) :
    let F (S : Finset V) := tv (marginalDist p (univ \ S)) (uniform ↥(univ \ S))
    tv (SquareFar.depol γ p) (uniform V) ^ 2 ≤ (∑ S, maskWeight γ S * F S) ^ 2 ∧
    (∑ S, maskWeight γ S * F S) ^ 2 ≤ ∑ S, maskWeight γ S * F S ^ 2 := by
  intro F
  have hw (S : Finset V) : 0 ≤ maskWeight γ S :=
    mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)
  refine ⟨pow_le_pow_left₀ (by unfold tv; positivity) ?_ 2,finite_jensen hw (mask_sum γ) F⟩
  have h := tv_readout hw (fun S => marginalDist p (univ \ S))
    (fun S => uniform ↥(univ \ S)) (fun S => fillKernel (1/2) S)
    (fillKernel_stochastic (by norm_num) (by norm_num))
  have hu : push (maskWeight γ) (fun S : Finset V =>
      push (uniform ↥(univ \ S)) (fillKernel (1/2) S)) = uniform V := by
    funext x
    simp only [push_uniform]
    rw [push, ← sum_mul, mask_sum, one_mul]
  rw [hu,← SquareFar.depol_mask_mixture] at h
  exact h

end Flags

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ} {ε γ : ℝ}

theorem paired_collision (hd : 0 < d) (S : Finset V) :
    let C := (2:ℝ)^(univ \ S).card *
      expectation d (fun ψ => ∑ y, marginalDist (bornProb ψ) (univ \ S) y ^ 2)
    C = (1/2) * ∑ H : Finset V, weights d H *
      ((1/2 : ℝ)^(H ∩ S).card + (1/2 : ℝ)^(Hᶜ ∩ S).card) ∧
    C ≤ (1+(1/2 : ℝ)^S.card)/2 * Z V d := by
  dsimp only
  rw [expected_collision hd]
  refine ⟨?_,weight_pairing d S⟩
  have hc : (∑ H, weights d H * (1/2 : ℝ)^(Hᶜ ∩ S).card) =
      ∑ H, weights d H * (1/2 : ℝ)^(H ∩ S).card := by
    rw [← sum_compl (fun H => weights d H * (1/2 : ℝ)^(H ∩ S).card)]
    simp_rw [weights_compl]
  simp only [mul_add,sum_add_distrib,hc]
  ring

theorem fixed_collision_chain (heven : Even (Fintype.card V)) (hd : 0 < d)
    (hm : Z V d ≤ 2 + ε^2) (S : Finset V) :
    let C := (2:ℝ)^(univ \ S).card *
      expectation d (fun ψ => ∑ y, marginalDist (bornProb ψ) (univ \ S) y ^ 2)
    4 * expectation d (fun ψ => fixedError S ψ ^ 2) ≤ C - 1 ∧
      C - 1 ≤ (1/2 : ℝ)^S.card + ε^2 := by
  dsimp only
  constructor
  · have hc : Continuous (fun ψ : State V =>
        ∑ y, marginalDist (bornProb ψ) (univ \ S) y ^ 2) := by
      unfold marginalDist marginalOn bornProb
      exact continuous_finset_sum _ fun _ _ =>
        (continuous_finset_sum _ fun _ _ => ((continuous_apply _).norm).pow 2).pow 2
    have h := expectation_mono d
      (f := fun ψ => 4 * fixedError S ψ ^ 2 + 1)
      (g := fun ψ => (2:ℝ)^(univ \ S).card *
        ∑ y, marginalDist (bornProb ψ) (univ \ S) y ^ 2)
      ((continuous_const.mul ((continuous_fixedError S).pow 2)).add continuous_const)
      (continuous_const.mul hc) (fun ψ hψ => by
        have hp := tv_collision (SquareFar.marginal_sum (bornProb_sum ψ hψ) (univ \ S))
        rw [Fintype.card_coe] at hp
        exact le_sub_iff_add_le.mp hp)
    rw [expectation_add d (continuous_const.mul ((continuous_fixedError S).pow 2)) continuous_const,
      expectation_const heven,expectation_mul,expectation_mul] at h
    exact le_sub_iff_add_le.mpr h
  have h := ((paired_collision hd S).2).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  linarith [mul_le_of_le_one_left (sq_nonneg ε) (half_le_one S.card)]

theorem depol_exp_threshold {n : ℕ} (hε : 0 < ε) (hγ : γ ≤ 1)
    (hr : 4 * log (1/ε) ≤ n * γ) :
    (1-γ/2)^n ≤ exp (-(n:ℝ) * γ / 2) ∧ exp (-(n:ℝ) * γ / 2) ≤ ε^2 := by
  rw [one_div,log_inv] at hr
  constructor
  · have he : 1 - γ/2 ≤ exp (-(γ/2)) := by linarith [add_one_le_exp (-(γ/2))]
    refine (pow_le_pow_left₀ (by linarith) he n).trans_eq ?_
    rw [← exp_nat_mul]
    congr 1
    ring
  calc
    _ ≤ exp (2 * log ε) := exp_le_exp.mpr (by linarith)
    _ = ε^2 := by rw [two_mul,exp_add,exp_log hε,sq]

theorem mean_tv_chain (heven : Even (Fintype.card V)) (hε : 0 < ε)
    {f : State V → ℝ} (hf : Continuous f)
    (hs : 4 * expectation d (fun ψ => f ψ ^ 2) ≤ ε^2 + ε^2) :
    expectation d f ≤ √(expectation d (fun ψ => f ψ ^ 2)) ∧
      √(expectation d (fun ψ => f ψ ^ 2)) ≤ ε / √2 ∧ ε / √2 ≤ ε := by
  have hj := expectation_jensen heven d hf
  refine ⟨?_,?_,(mean_of_square heven hε hf hs).2⟩
  · exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hj))
  rw [sqrt_le_iff,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨by positivity,by linarith⟩

end
end Paper.AllToAll
