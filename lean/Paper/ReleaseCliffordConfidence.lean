import Paper.ReleaseCliffordTail
import Paper.RouteCliffordUniform

/-!
# SM S11, Figure 4b. What can be inferred from finitely many Clifford trials?

The population target is TV for the noisy sampler, averaged over signed
Cliffords. The plotted quantity is the empirical mean of half-counts
from the unsigned replay. The intermediate score 1 - 2⁻ᵏ is the exact TV
before mixing over flags and masks. Its unit range gives a lower-tail
bound for the plot relative to the physical target independent of L.
-/
set_option autoImplicit false

namespace Paper.ReleaseClifford

open Finset FinalLayer Paper.Circuit Paper.Empirical Paper.Empirical.Binary
open Paper.ObservableMean Paper.RouteClifford
open scoped Classical
noncomputable section

variable {m L : ℕ} {C : Replay.Decoder} {p q : ℝ}

private theorem unit_violation (k : ℕ) : violation k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)),
    sub_le_self _ (by positivity)⟩

/-- Normalized single-trial weights and the upper bound supplied by
the expectation of the exact retained TV. -/
private theorem signed_inputs (L : ℕ) (e : Fin 720 ≃ Generator.Action) (hC : Replay.Correct C)
    (hp : p ∈ Set.Icc (0 : ℝ) (15/16)) (hq : q ∈ Set.Icc (0 : ℝ) (1/2)) :
    let G := signedGates L e
    let k := trialCount (gates L e) C 8
    let ν := trialWeight (gates L e) (uniformIDs L) p q
    let D := mean (uniformSigned L) (fun i => tv (target p q (G i)) (sampler p q 8 (G i)))
    ((∀ x, 0 ≤ ν x) ∧ (∑ x, ν x) = 1) ∧ D ≤ mean ν (violation ∘ k) := by
  have hs := (figure_batch L e hC hp hq Nat.one_pos).1
  have hd := (signed_batch L e hC hp hq Nat.one_pos).1
  rw [empirical_mean hs.2 _ Nat.one_pos] at hd
  exact ⟨hs, hd⟩

/-- The Figure 4b estimator is unbiased for the population bound B.
The lower-tail guarantee compares it to the physical mean D, which can
be strictly smaller. The event includes a falsely certified threshold
when the observed mean is below the threshold by at least ε. -/
theorem signed_confidence (L : ℕ) (e : Fin 720 ≃ Generator.Action) (hC : Replay.Correct C)
    (hp : p ∈ Set.Icc (0 : ℝ) (15/16)) (hq : q ∈ Set.Icc (0 : ℝ) (1/2))
    (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε) :
    let G := signedGates L e
    let k := trialCount (gates L e) C 8
    let ν := trialWeight (gates L e) (uniformIDs L) p q
    let D := mean (uniformSigned L) (fun i => tv (target p q (G i)) (sampler p q 8 (G i)))
    let B := mean (uniformSigned L) (population p q 8 ∘ G)
    let estimate := fun xs : Fin m → Trial (gates L e) => empirical (fun x => (k x : ℝ) / 2) xs
    D ≤ B ∧ mean (iid ν) estimate = B ∧
      chance (iid ν) (fun xs => estimate xs + ε ≤ D) ≤ Real.exp (-2 * m * ε^2) := by
  intro G k ν D B estimate
  obtain ⟨hD, hE, hB⟩ := signed_batch L e hC hp hq hm
  refine ⟨(hD.trans hE).trans hB.le, hB, ?_⟩
  obtain ⟨⟨hn,hs⟩,hd⟩ := signed_inputs L e hC hp hq
  apply lower_tail hn hs (f := violation ∘ k) (fun x => unit_violation (k x)) hm hε
  intro xs hx
  refine (add_le_add_right ?_ ε).trans (hx.trans hd)
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => (violation_bound (k (xs i))).1)
    (by positivity)

private theorem no_hits {I : Type} (G : I → List (Operation (Site L))) (hC : Replay.Correct C)
    (i : I) (b : Fin (G i).length → Bool) :
    trialCount G C 8 ⟨i,b,univ⟩ = 0 := by
  simp [trialCount, replay_hits hC, ← hits_card, misses]

private theorem all_erased (L : ℕ) (e : Fin 720 ≃ Generator.Action) (hC : Replay.Correct C)
    (hp : p ∈ Set.Icc (0 : ℝ) (15/16)) (hq : q ∈ Set.Icc (0 : ℝ) (1/2)) :
    let k := trialCount (gates L e) C 8
    let ν := trialWeight (gates L e) (uniformIDs L) p q
    (2 * q)^(L^2) ≤ chance ν (fun x => (k x : ℝ) / 2 = 0) := by
  intro k ν
  have hs : ∑ i, uniformIDs L i = 1 := by
    apply iid_sum
    norm_num
  have hn : ∀ x, 0 ≤ ν x := (signed_inputs L e hC hp hq).1.1
  have hw : maskWeight (2*q) (univ : Finset (Site L)) = (2*q)^(L^2) := by
    simp [maskWeight, Site, sq]
  unfold chance
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ i : GateIDs L, ∑ b : Fin (gates L e i).length → Bool, ν ⟨i,b,univ⟩ := by
      simp only [ν, trialWeight, hw, ← sum_mul, ← mul_sum, flag_sum, mul_one, hs, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => sum_le_sum fun b _ => ?_
      have h : (k ⟨i,b,univ⟩ : ℝ) / 2 = 0 := by simp [k, no_hits _ hC]
      apply le_trans _ (single_le_sum (fun S _ => ite_nonneg (hn _) le_rfl) (mem_univ univ))
      rw [if_pos h]

/-- The upper bound is sharper than the general tail inequality for an
all-zero observation. The lower bound comes from erasing every readout.
In particular, for q > 0 a zero plot has positive probability even if
the true mean physical TV is positive. -/
theorem signed_zero (L : ℕ) (e : Fin 720 ≃ Generator.Action) (hC : Replay.Correct C)
    (hp : p ∈ Set.Icc (0 : ℝ) (15/16)) (hq : q ∈ Set.Icc (0 : ℝ) (1/2))
    (hm : 0 < m) :
    let G := signedGates L e
    let k := trialCount (gates L e) C 8
    let ν := trialWeight (gates L e) (uniformIDs L) p q
    let D := mean (uniformSigned L) (fun i => tv (target p q (G i)) (sampler p q 8 (G i)))
    let estimate := fun xs : Fin m → Trial (gates L e) => empirical (fun x => (k x : ℝ) / 2) xs
    let P := chance (iid ν) (fun xs => estimate xs = 0)
    ((2 * q)^(L^2))^m ≤ P ∧ P ≤ (1 - D)^m := by
  intro G k ν D estimate P
  obtain ⟨⟨hn,hs⟩,hd⟩ := signed_inputs L e hC hp hq
  have hzero := chance_zero ν (f := fun x => (k x : ℝ) / 2) (fun x => by positivity) hm
  unfold P estimate
  rw [hzero]
  have h₀ : 0 ≤ (2 * q)^(L^2) := pow_nonneg (mul_nonneg (by norm_num) hq.1) _
  have h₁ := all_erased L e hC hp hq
  refine ⟨pow_le_pow_left₀ h₀ h₁ _, pow_le_pow_left₀ (h₀.trans h₁) ?_ _⟩
  apply le_trans _ (sub_le_sub_left hd 1)
  change chance ν _ ≤ 1 - mean ν (violation ∘ k)
  rw [← hs, mean, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [Function.comp_apply]
  split_ifs with h
  · have he : k x = 0 := by simpa using h
    simp [he, violation, ν]
  · exact sub_nonneg.mpr (mul_le_of_le_one_right (hn x) (unit_violation _).2)

/-- The two-sided comparison to the population *half-count*, as opposed
to a one-sided certificate for the physical TV. At most L² sites can
contribute to the score. -/
theorem signed_estimate (hL : 0 < L) (e : Fin 720 ≃ Generator.Action) (hC : Replay.Correct C)
    (hp : p ∈ Set.Icc (0 : ℝ) (15/16)) (hq : q ∈ Set.Icc (0 : ℝ) (1/2))
    (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε) :
    let k := trialCount (gates L e) C 8
    let ν := trialWeight (gates L e) (uniformIDs L) p q
    let B := mean (uniformSigned L) (population p q 8 ∘ signedGates L e)
    let estimate := fun xs : Fin m → Trial (gates L e) => empirical (fun x => (k x : ℝ) / 2) xs
    chance (iid ν) (fun xs => ε ≤ |estimate xs - B|) ≤
      2 * Real.exp (-2 * m * (ε / ((L : ℝ)^2 / 2))^2) := by
  intro k ν B estimate
  obtain ⟨hn,hs⟩ := (signed_inputs L e hC hp hq).1
  have hb := (signed_batch L e hC hp hq hm).2.2
  rw [empirical_mean hs _ hm] at hb
  have hf (x : Trial (gates L e)) : (k x : ℝ) / 2 ∈ Set.Icc (0 : ℝ) ((L : ℝ)^2 / 2) := by
    refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (by norm_num)⟩
    have hk : k x ≤ L^2 := by
      unfold k trialCount
      rw [replay_hits hC, ← hits_card]
      exact card_le_univ _ |>.trans (by simp [Site, sq])
    exact_mod_cast hk
  unfold B
  rw [← hb]
  exact two_sided hn hs (by positivity) hf hm hε

end
end Paper.ReleaseClifford
