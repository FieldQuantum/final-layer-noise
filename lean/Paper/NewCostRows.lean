import Paper.BandFlags
import Paper.ReviewTensorlocalTarget

/-!
# The mean number of successful rows in the late sweep

At SM 226 and 1719–1726, the number H counts successful rows *before*
capping the selected representatives at w. Constants in the lower bound
are those of the printed argument. No lower bound on N or k alone would
imply this comparison for all targets.
-/

set_option autoImplicit false
namespace Paper.NewCost
open Finset Real FinalLayer Paper.BandFlags Paper.SingleSiteConcrete
noncomputable section

variable {L N k : ℕ} {γ D : ℝ} {V : Type} [Fintype V] [DecidableEq V]

private theorem shifted_mean (p a : ℝ) (k : ℕ) :
    trials p k (fun h => (h : ℝ) + a) = k * p + a := by
  induction k generalizing a with
  | zero => simp [trials]
  | succ k ih =>
    have shift : (fun h : ℕ => (↑(h+1) : ℝ) + a) = fun h : ℕ => (h:ℝ) + (1+a) := by
      funext h
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    rw [trials, shift, ih, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- For each injective representative array, averaging over the whole
mask is enough. The two endpoint rates are allowed. -/
theorem mean_rows (γ : ℝ) (rep : Fin k × Fin N → V) (hi : Function.Injective rep) :
    (∑ S : Finset V, maskWeight γ S * (succRows (flags rep S)).card) =
      (k : ℝ) * (1-(1-γ)^N) := by
  rw [maskWeight_succRows_eq_trials γ rep hi (fun h => (h:ℝ))]
  simpa only [add_zero] using shifted_mean (1-(1-γ)^N) 0 k

theorem random_representatives {A : Type*} [Fintype A] (μ : A → ℝ)
    (hμ : ∑ a, μ a = 1) (γ : ℝ) (rep : A → Fin k × Fin N → V)
    (hi : ∀ a, Function.Injective (rep a)) :
    (∑ a, μ a * ∑ S : Finset V, maskWeight γ S * (succRows (flags (rep a) S)).card) =
      (k : ℝ) * (1-(1-γ)^N) := by
  simp only [fun a => mean_rows γ (rep a) (hi a), ← sum_mul, hμ, one_mul]

/-- Exact lower constant under the large-grid row-count hypotheses. -/
theorem mean_lower (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (hD : (1:ℝ) ≤ D)
    (hN : (L:ℝ) ≤ D*N) (hk : (L:ℝ) ≤ 8*D*k) :
    (1 - exp (-1))/(8*D^2) * min ((L:ℝ)^2 * γ) L ≤
      (k:ℝ) * (1-(1-γ)^N) := by
  have hD0 := zero_lt_one.trans_le hD
  have hs : 0 ≤ 1 - exp (-1) := sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
  have hp : min ((L:ℝ)^2 * γ) L ≤ 8*D^2 * (min (γ*N) 1 * k) := by
    rcases le_total (γ*N) 1 with h | h
    · rw [min_eq_left h]
      refine (min_le_left _ _).trans ?_
      have hc := mul_le_mul_of_nonneg_right
        (mul_le_mul hN hk (by positivity) (by positivity)) h₀
      rw [sq]
      exact hc.trans_eq (by ring)
    · rw [min_eq_right h, one_mul]
      refine (min_le_right _ _).trans (hk.trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by nlinarith : D ≤ D^2) (by norm_num)) (Nat.cast_nonneg _)
  rw [mul_comm (k:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Methods.row_success h₀ h₁ N) (Nat.cast_nonneg k))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hp hs).trans_eq (by ring)

/-- The matching upper bound does not need the geometric lower bounds. -/
theorem mean_upper (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (hN : N ≤ L) (hk : k ≤ L) :
    (k:ℝ) * (1-(1-γ)^N) ≤ min ((L:ℝ)^2 * γ) L := by
  have hp := one_add_mul_le_pow (show (-2 : ℝ) ≤ -γ by linarith) N
  rw [← sub_eq_add_neg] at hp
  have h : 1-(1-γ)^N ≤ (N:ℝ) * γ := by linarith
  have hk' : (k:ℝ) ≤ L := by exact_mod_cast hk
  refine le_min ?_ ((mul_le_of_le_one_right (Nat.cast_nonneg k)
    (success_bounds h₀ h₁ N).2).trans hk')
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)).trans ?_
  rw [← mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hk' (by exact_mod_cast hN) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h₀

theorem mean_order (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (hD : (1:ℝ) ≤ D)
    (hN : (L:ℝ) ≤ D*N) (hk : (L:ℝ) ≤ 8*D*k) (hN' : N ≤ L) (hk' : k ≤ L)
    (rep : Fin k × Fin N → V) (hi : Function.Injective rep) :
    let μ := ∑ S : Finset V, maskWeight γ S * (succRows (flags rep S)).card
    let r := min ((L:ℝ)^2 * γ) L
    (1 - exp (-1))/(8*D^2) * r ≤ μ ∧ μ ≤ r := by
  dsimp only
  rw [mean_rows γ rep hi]
  exact ⟨mean_lower h₀ h₁ hD hN hk, mean_upper h₀ h₁ hN' hk'⟩

/-- The capped iteration uses at most w of the successes. -/
theorem cap (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (w : ℕ) (rep : Fin k × Fin N → V) (hi : Function.Injective rep) :
    let p := 1-(1-γ)^N
    (∑ S : Finset V, maskWeight γ S * a^min w (succRows (flags rep S)).card) ≤
      a^w + (1-p+p*a)^k ∧
      a^w + (1-p+p*a)^k ≤ a^w + exp (-((1-a)*(k*p))) := by
  intro p
  obtain ⟨hp,hp'⟩ := success_bounds h₀ h₁ N
  rw [maskWeight_succRows_eq_trials γ rep hi (fun h => a^min w h),
    show 1-p+p*a = 1-(1-a)*p by ring]
  constructor
  · have ht := trials_mono hp hp' k (f := fun h => a^min w h)
      (g := fun h => a^w + 1*a^h) (fun h _ => by simpa using (Methods.cap_power ha ha' w h).2)
    rwa [trials_geometric, one_mul] at ht
  · apply add_le_add_left
    rw [mul_comm (k:ℝ), ← mul_assoc]
    exact power_tail ha hp hp' k

end
end Paper.NewCost
