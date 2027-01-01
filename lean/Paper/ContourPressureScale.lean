import Paper.ContourPressureDefs
import Paper.DepthCountCosts
import Paper.DepthProofScale

/-!
# Weighted sums grouped by length

In the scaled rectangle the number of possible roots can increase by a
factor of `x^p`. A surviving length of at least `5*p` compensates for this
increase through the shift in temperature. We only require the lower
bound on lengths of contours that actually occur.
-/

set_option autoImplicit false

namespace Paper.ContourPressure
open Finset Real Paper.DepthProof Paper.DepthCount.Walk

noncomputable section

variable {α : Type*}

theorem sum_by_length (len : α → ℕ) (S : Finset α) (f : ℕ → ℝ)
    (g : ℕ → ℕ) (n : ℕ) (hpos : ∀ m, 0 ≤ f m)
    (hcover : ∀ i ∈ S, ∃ k < n, len i = g k) :
    ∑ i ∈ S, f (len i) ≤
      ∑ k ∈ range n, ((S.filter fun i => len i = g k).card : ℝ) * f (g k) := by
  simp_rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨k, hk, he⟩ := hcover i hi
  refine le_trans ?_ (single_le_sum (f := fun j => if len i = g j then f (g j) else 0)
    (fun j _ => ite_nonneg (hpos (g j)) le_rfl) (mem_range.mpr hk))
  simp [he]

theorem damp {x t : ℝ} {m p : ℕ} (hx : 1 ≤ x) (hm : 5 * p ≤ m) :
    x^p * exp (-(t + shift x) * m) ≤ exp (-t)^m := by
  have hp : 0 < x := by linarith
  have hn : (5 : ℝ) * p ≤ m := by exact_mod_cast hm
  have he : exp ((p : ℝ) * log x) = x^p := by rw [exp_nat_mul, exp_log hp]
  rw [← he, ← exp_add, ← exp_nat_mul, exp_le_exp]
  unfold shift
  linarith only [mul_le_mul_of_nonneg_right hn (log_nonneg hx)]

/-- A common estimate for the five classes. The function `g` lists the
possible lengths, while `R` bounds their multiplicities per root. -/
theorem sum_scaled {len : α → ℕ} {S : Finset α} {x A A₀ : ℝ} {p : ℕ}
    (t : ℝ) (g : ℕ → ℕ) (n : ℕ) (R : ℕ → ℝ)
    (hx : 1 ≤ x) (hA : A ≤ A₀*x^p) (h₀ : 0 ≤ A₀)
    (hmin : ∀ i ∈ S, 5 * p ≤ len i)
    (hcover : ∀ i ∈ S, ∃ k < n, len i = g k)
    (hR : ∀ k, 0 ≤ R k)
    (hcount : ∀ k, ((S.filter fun i => len i = g k).card : ℝ) ≤ A * R k) :
    (∑ i ∈ S, exp (-(t + shift x) * len i)) ≤
      A₀ * ∑ k ∈ range n, R k * exp (-t)^(g k) := by
  refine le_trans (sum_by_length len S (fun m => exp (-(t + shift x) * m))
    g n (fun _ => (exp_pos _).le) hcover) ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hr := hR k
  by_cases hs : (S.filter fun i => len i = g k).Nonempty
  · obtain ⟨i, hi⟩ := hs
    have ⟨hi', hi''⟩ := mem_filter.mp hi
    have hm : 5 * p ≤ g k := hi'' ▸ hmin i hi'
    have hb := (hcount k).trans (mul_le_mul_of_nonneg_right hA hr)
    calc
      _ ≤ A₀ * x^p * R k * exp (-(t + shift x) * g k) :=
        mul_le_mul_of_nonneg_right hb (exp_pos _).le
      _ = A₀ * R k * (x^p * exp (-(t + shift x) * g k)) := by ring
      _ ≤ A₀ * R k * exp (-t)^(g k) :=
        mul_le_mul_of_nonneg_left (damp hx hm) (mul_nonneg h₀ hr)
      _ = _ := by rw [mul_assoc]
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero, zero_mul]
    positivity

end
end Paper.ContourPressure
