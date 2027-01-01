import Paper.NewCostRows
import Paper.LiteralScaleMask

/-!
# Forward sweep in Methods and SM 1716–1725

The early whole-block estimate and the late post-selection estimate
use the same decay rate. The late estimate takes exactly the law of
successful rows supplied by the exterior mask comparison.
-/

set_option autoImplicit false
namespace Paper.NewMethods
open Real Finset FinalLayer
noncomputable section

variable {γ a D lam β : ℝ}

/-- The capped row estimate for the exact Bernoulli rate in SM 1722. -/
theorem capped_rows (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (w k N : ℕ) :
    let p := 1-(1-γ)^N
    (∑ A : Finset (Fin k), maskWeight p A * a^min w A.card) ≤
      a^w + exp (-((1-a)*((k:ℝ)*p))) := by
  intro p
  let g (x : ℕ) := a^min w x
  let rep : Fin k × Fin N → Fin k × Fin N := id
  have hi : Function.Injective rep := Function.injective_id
  obtain ⟨h,h'⟩ := NewCost.cap h₀ h₁ ha ha' w rep hi
  rw [LiteralScale.row_count p k g]
  rw [BandFlags.maskWeight_succRows_eq_trials γ rep hi g] at h
  exact h.trans h'

/-- The switch at nγ = L charges the saturated discount to the
window part. The decay rate is chosen before L, w and γ. -/
theorem sweep (hD : 1 ≤ D) (hlam : 0 < lam) (hb : 0 < β)
    (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {L w : ℕ} {γ : ℝ}, w ≤ L → 0 ≤ γ → γ ≤ 1 →
      (∀ s : ℕ, (L:ℝ) ≤ 4*D*s →
        exp (-lam*w) + exp (-β*s) ≤ 2*exp (-c*w)) ∧
      (∀ k N : ℕ, (L:ℝ) ≤ D*N → (L:ℝ) ≤ 8*D*k →
        let p := 1-(1-γ)^N
        exp (-lam/2*w) + (∑ A : Finset (Fin k), maskWeight p A * a^min w A.card) ≤
          3*exp (-c*w) + exp (-c*((L:ℝ)^2*γ))) := by
  have hD' := zero_lt_one.trans_le hD
  let b := (1 - exp (-1))/(8*D^2)
  have hp : 0 < b := div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))) (by positivity)
  let c := min (min (lam/2) (β/(4*D))) (min (1-a) ((1-a)*b))
  have hv : 0 < 1-a := sub_pos.mpr ha'
  have hc : 0 < c := by unfold c; positivity
  have hl : c ≤ lam/2 := (min_le_left _ _).trans (min_le_left _ _)
  have he : c ≤ β/(4*D) := (min_le_left _ _).trans (min_le_right _ _)
  have hx : c ≤ 1-a := (min_le_right _ _).trans (min_le_left _ _)
  have hy : c ≤ (1-a)*b := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,hc,?_⟩
  intro L w γ hw h₀ h₁
  have hw' : (w:ℝ) ≤ L := Nat.cast_le.mpr hw
  constructor
  · intro s hs
    have hs' : c*w ≤ β*s := calc
      _ ≤ c*(4*D*s) := mul_le_mul_of_nonneg_left (hw'.trans hs) hc.le
      _ = c*(4*D)*s := (mul_assoc _ _ _).symm
      _ ≤ β*s := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp he)
        (Nat.cast_nonneg _)
    rw [two_mul]
    exact add_le_add (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (by linarith only [hl,hlam] : c ≤ lam)) (Nat.cast_nonneg _)))
      (exp_le_exp.mpr (by linarith only [hs']))
  · intro k N hN hk p
    have hl' : exp (-lam/2*w) ≤ exp (-c*w) := by
      rw [neg_div, exp_le_exp]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hl) (Nat.cast_nonneg _)
    have ha'' : a^w ≤ exp (-c*w) := by
      rw [mul_comm (-c),exp_nat_mul]
      exact pow_le_pow_left₀ ha (by linarith only [hx,add_one_le_exp (-c)]) _
    let z := (L:ℝ)^2*γ
    have hz : 0 ≤ z := by unfold z; positivity
    have ht : c * min z L ≤ (1-a)*((k:ℝ)*p) := calc
      _ ≤ (1-a)*b * min z L := mul_le_mul_of_nonneg_right hy (by positivity)
      _ = (1-a)*(b * min z L) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (NewCost.mean_lower h₀ h₁ hD hN hk) hv.le
    have ht' : exp (-((1-a)*((k:ℝ)*p))) ≤ exp (-c*w) + exp (-c*z) := by
      rcases le_total z (L:ℝ) with h|h
      · rw [min_eq_left h] at ht
        apply le_add_of_nonneg_of_le (exp_pos _).le
        rw [exp_le_exp,neg_mul]
        exact neg_le_neg ht
      · rw [min_eq_right h] at ht
        have hh := (mul_le_mul_of_nonneg_left hw' hc.le).trans ht
        apply le_add_of_le_of_nonneg _ (exp_pos _).le
        rw [exp_le_exp,neg_mul]
        exact neg_le_neg hh
    have hh := (capped_rows h₀ h₁ ha ha'.le w k N).trans (add_le_add ha'' ht')
    apply (add_le_add hl' hh).trans
    change exp (-c*w) + (exp (-c*w) + (exp (-c*w) + exp (-c*z))) ≤
      3*exp (-c*w) + exp (-c*z)
    exact le_of_eq (by ring)

end
end Paper.NewMethods
