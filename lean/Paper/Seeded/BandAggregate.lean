import Paper.Seeded.BandCorner
import Paper.Seeded.BandTail

/-!
# From the two site estimates to the refined TV bound

ArXiv supplement, `sm:bands`, "Single losses and the sum over targets".
The window term is paid at every site. The loss term always carries the
two geometric decay factors and is summed by corner coordinates before
reducing the window exponent. No n-dependent multiple of the loss term
is absorbed using a probability bound.
-/

set_option autoImplicit false
namespace Paper.Seeded.BandAggregate

open Finset Real Paper.Seeded.Circuit Paper.Seeded.CoarseGrid Paper.Seeded.BandGeometry

noncomputable section

variable {L d : ℕ}

/-- Block-order contribution for a target after averaging over the mask. -/
def majorant (A c x γ : ℝ) (d w : ℕ) (i : Site L) : ℝ :=
  A * ((↑(L*L) : ℝ)^2 * exp (-c*w) + exp (-c*w) +
    (exp (-c*w) + exp (-c*(↑(L*L)*γ))) * (x^futureCount d i * x^rightCount d i))

/-- Scalar accounting. Here z and y denote the window and loss exponentials,
S is the actual corner sum and K its size-independent upper bound. -/
private lemma account {A R n z y S K : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hn : 1 ≤ n) (hz : 0 ≤ z) (hy : 0 ≤ y) (hk : 0 ≤ K) (hs : S ≤ K) :
    (A * (n * (n^2*z + z) + (z+y)*S) + n * (R * (n^2*z))) / 2 ≤
      ((A*(2+K) + R)/2) * (n^3*z + y) := by
  have hn3 : n ≤ n^3 := by
    simpa using pow_le_pow_right₀ hn (show 1 ≤ (3 : ℕ) by decide)
  have hwindow : n * (n^2*z + z) ≤ 2 * (n^3*z + y) := by
    linarith only [mul_le_mul_of_nonneg_right hn3 hz, hy]
  have hcorner : (z+y)*S ≤ (n^3*z + y)*K :=
    (mul_le_mul_of_nonneg_left hs (add_nonneg hz hy)).trans
      (mul_le_mul_of_nonneg_right (add_le_add
        (le_mul_of_one_le_left hz (hn.trans hn3)) le_rfl) hk)
  have hrow : n * (R * (n^2*z)) ≤ R * (n^3*z + y) := by
    linarith only [mul_nonneg hr hy]
  have hsum := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hwindow hcorner) ha) hrow
  refine (div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

/-- Aggregate the block and physical-row comparisons. The witness C is
uniform in L, w and γ. E may also be an error minus a rounding allowance,
so only an upper bound on E is needed. -/
theorem aggregate {A c x : ℝ} (hd : 1 ≤ d) (ha : 0 < A) (hc : 0 < c)
    (hx : 0 ≤ x) (hx1 : x < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L w : ℕ) (γ E : ℝ), 2 ≤ L → 1 ≤ N_of_Ld L d →
      0 ≤ γ → E ≤ 1 →
      E ≤ (∑ i : Site L, (majorant A c x γ d w i + (16 * exp 1 * (exp 1 + 1)) *
        ((↑(L*L) : ℝ)^2 * exp (-c*w)))) / 2 →
      E ≤ C * (↑(L*L) * exp (-(c/3)*w) + exp (-(c/3)*(↑(L*L)*γ))) := by
  let K := (blockCap d : ℝ) * (1 / (1-x))^2
  let R := 16 * exp 1 * (exp 1 + 1)
  let C := max 1 ((A*(2+K) + R)/2)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  intro L w γ E hL hN hγ hTV hE
  have hn : (1 : ℝ) ≤ ↑(L*L) := by
    exact_mod_cast (one_le_mul_of_one_le_of_one_le (by omega : 1 ≤ L) (by omega : 1 ≤ L))
  apply BandTail.absorb_window hn hc.le hγ hC hTV
  have hs := BandCorner.corner_sum hd hN hx hx1
  have hr : 0 ≤ R := by unfold R; positivity
  have hk : 0 ≤ K := by unfold K; positivity
  have h := account ha.le hr hn (exp_pos (-c*w)).le (exp_pos (-c*(↑(L*L)*γ))).le hk hs
  refine hE.trans (le_trans (le_of_eq ?_) (h.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
  unfold majorant
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, sum_const,
    card_univ, show Fintype.card (Site L) = L*L by simp [Site], nsmul_eq_mul, nsmul_eq_mul]

end
end Paper.Seeded.BandAggregate
