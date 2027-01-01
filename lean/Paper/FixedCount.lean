import Paper.AdaptiveWindow

/-! SM, corollary "A fixed number of missing outcomes". The mask is uniform on a
cardinality class. The estimate need not hold for each fixed adversarial mask. -/
set_option autoImplicit false
namespace Paper.FixedCount
open Finset Real FinalLayer Paper.Circuit Paper.AdaptiveWindow
noncomputable section

def countMass (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  p ^ j * (1 - p) ^ (n - j) * n.choose j

/-- Adjacent masses compared without dividing by p or 1-p. -/
private lemma adjacent {n j : ℕ} (hj : j < n) (p : ℝ) :
    ((j : ℝ) + 1) * (countMass n p (j + 1) - countMass n p j) =
      p ^ j * (1 - p) ^ (n - (j + 1)) * n.choose j *
        (↑n * p + p - (↑j + 1)) := by
  have hc : (n.choose (j + 1) : ℝ) * (↑j + 1) = (n.choose j : ℝ) * (↑n - ↑j) := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq n j
  have he : (1 - p) ^ (n - j) = (1 - p) ^ (n - (j + 1)) * (1 - p) := by
    rw [← pow_succ, show n - (j + 1) + 1 = n - j by omega]
  unfold countMass
  rw [he, pow_succ]
  linear_combination (p ^ j * (1 - p) ^ (n - (j + 1)) * p) * hc

theorem mode {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≤ n)
    (hm : ↑n * p = ↑k) (j : ℕ) (hj : j ≤ n) : countMass n p j ≤ countMass n p k := by
  have step (i : ℕ) (hi : i < n) :
      (i < k → countMass n p i ≤ countMass n p (i+1)) ∧
      (k ≤ i → countMass n p (i+1) ≤ countMass n p i) := by
    have h := adjacent hi p
    rw [hm] at h
    have hnn : 0 ≤ p ^ i * (1 - p) ^ (n - (i + 1)) * n.choose i :=
      mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)) (Nat.cast_nonneg _)
    have hpos : 0 < (i : ℝ) + 1 := by positivity
    constructor
    · intro hik
      have hcast : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
      apply le_of_mul_le_mul_left _ hpos
      rw [mul_sub] at h
      linarith [mul_nonneg hnn (show 0 ≤ (k : ℝ) + p - (↑i + 1) by linarith)]
    · intro hki
      have hcast : (k : ℝ) ≤ i := by exact_mod_cast hki
      apply le_of_mul_le_mul_left _ hpos
      rw [mul_sub] at h
      linarith [mul_nonpos_of_nonneg_of_nonpos hnn
        (show (k : ℝ) + p - (↑i + 1) ≤ 0 by linarith)]
  rcases le_total j k with hjk | hkj
  · exact Nat.decreasingInduction (motive := fun i _ => countMass n p i ≤ countMass n p k)
      (fun i hi ih => ((step i (by omega)).1 hi).trans ih) le_rfl hjk
  · induction j, hkj using Nat.le_induction with
    | base => exact le_rfl
    | succ i hki ih => exact ((step i (by omega)).2 hki).trans (ih (by omega))

theorem mode_mass {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≤ n)
    (hm : ↑n * p = ↑k) : 1 ≤ (↑n + 1) * countMass n p k := by
  calc
    (1 : ℝ) = (p + (1 - p)) ^ n := by simp
    _ = ∑ j ∈ range (n+1), countMass n p j := add_pow _ _ _
    _ ≤ ∑ _j ∈ range (n+1), countMass n p k :=
      sum_le_sum fun j hj => mode hp hp' hk hm j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]

variable {V : Type} [Fintype V] [DecidableEq V]

def uniformMean (k : ℕ) (f : Finset V → ℝ) : ℝ :=
  (∑ S ∈ powersetCard k (univ : Finset V), f S) / (Fintype.card V).choose k

theorem condition_of_mass {n k : ℕ} (hn : Fintype.card V = n) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≤ n) {D : ℝ} (hD : 0 ≤ D) (hmode : 1 ≤ D * countMass n p k)
    {f : Finset V → ℝ} (hf : ∀ S, 0 ≤ f S) :
    uniformMean k f ≤ D * ∑ S, maskWeight p S * f S := by
  have hpos : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hnn : 0 ≤ uniformMean k f := by
    unfold uniformMean
    rw [hn]
    exact div_nonneg (sum_nonneg fun S _ => hf S) hpos.le
  have he : countMass n p k * uniformMean k f =
      ∑ S ∈ powersetCard k (univ : Finset V), maskWeight p S * f S := by
    unfold countMass uniformMean
    rw [hn, mul_assoc, mul_div_cancel₀ _ hpos.ne', mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [maskWeight, card_sdiff (subset_univ S), card_univ, hn, (mem_powersetCard.mp hS).2]
  calc
    _ ≤ D * countMass n p k * uniformMean k f :=
      le_mul_of_one_le_left hnn hmode
    _ ≤ _ := by
      rw [mul_assoc, he]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun S _ _ => mul_nonneg (mul_nonneg (pow_nonneg hp _)
          (pow_nonneg (sub_nonneg.mpr hp') _)) (hf S)) hD

/-- For n p = k the cost of conditioning is at most n+1, including k=0 and k=n. -/
theorem condition_on_count {n k : ℕ} (hn : Fintype.card V = n) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k ≤ n) (hm : ↑n * p = ↑k)
    {f : Finset V → ℝ} (hf : ∀ S, 0 ≤ f S) :
    uniformMean k f ≤ (↑n + 1) * ∑ S, maskWeight p S * f S :=
  condition_of_mass hn hp hp' hk (by positivity) (mode_mass hp hp' hk hm) hf

/-- The concrete corollary, with ε/2 left for additional numerical errors. -/
theorem fixed_count_retained :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧
      ∀ (L k : ℕ) (ε : ℝ), 2 ≤ L * L → k ≤ L * L → 0 < ε → ε ≤ 1 →
        let n : ℝ := ↑(L * L)
        let z := K * log (n * (n + 1) / ε)
        z ≤ k → uniformMean k (maskError L d (window L z)) ≤ ε / 2 := by
  obtain ⟨d₀, h16, h⟩ := adaptive_retained
  refine ⟨d₀, h16, fun d hd => ?_⟩
  obtain ⟨K, hK, hr⟩ := h d hd
  refine ⟨K, hK, ?_⟩
  intro L k ε hn hk hε hε' n z hz
  have hn0 : 0 < n := by unfold n; exact_mod_cast (show 0 < L * L by omega)
  let p := (k : ℝ) / n
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one hn0).mpr (by unfold n; exact_mod_cast hk)
  have hm : n * p = k := mul_div_cancel₀ _ hn0.ne'
  have he : n / (ε / (n + 1)) = n * (n + 1) / ε := by field_simp
  have hz' : K * log (n / (ε / (n + 1))) = z := by rw [he]
  have ht : ε / (n + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hb := hr L (ε / (n + 1)) p hn (by positivity) ht hp hp' (by rw [hz', hm]; exact hz)
  rw [hz'] at hb
  refine (condition_on_count (n := L * L) (by simp [Site]) hp hp' hk hm
    (maskError_nonneg L d (window L z))).trans ?_
  calc
    _ ≤ (n + 1) * (ε / (n + 1) / 2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε / 2 := by field_simp; ring

end
end Paper.FixedCount
