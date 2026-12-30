import Paper.EmpiricalWindow
import Paper.EmpiricalResources
import Paper.EmpiricalFit
import Mathlib.Data.Real.Sign

/-!
# Plot conventions, units and arithmetic consequences

The input widths and sample means belong to finite numerical experiments.
The interval estimates below state which decimal inputs are used. They
verify the deductions from those inputs without a floating point oracle.
-/

set_option autoImplicit false
namespace Paper.ReviewIterate.Figures

open Finset FinalLayer Paper.ObservableMean Paper.Empirical
noncomputable section

def pairSign {m : ℕ} (x : Fin (m+m) → Bool) : ℝ :=
  (-1:ℝ) ^ ∑ j : Fin m, (x (Fin.castAdd m j)).toNat * (x (Fin.natAdd m j)).toNat

def majority {m : ℕ} (x : Fin m → Bool) : ℝ := Real.sign (∑ j, signBit (x j))

theorem majority_tie {m : ℕ} (x : Fin m → Bool) (h : ∑ j, signBit (x j) = 0) :
    majority x = 0 := by rw [majority,h,Real.sign_zero]

theorem pair_majority {m : ℕ} (p q : (Fin (m+m) → Bool) → ℝ) :
    |mean q pairSign - mean p pairSign| ≤ 2 * tv p q ∧
    |mean q majority - mean p majority| ≤ 2 * tv p q := by
  constructor
  · exact ObservableMean.bias p q fun x => by simp [pairSign,abs_pow]
  apply ObservableMean.bias
  intro x
  unfold majority
  rcases Real.sign_apply_eq (∑ j, signBit (x j)) with e | e | e <;> norm_num [e]

/-- Averages of absolute biases, including arbitrary circuit weights. -/
theorem average_bias {X Ω : Type} [Fintype X] [Fintype Ω] (p q : Ω → X → ℝ)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (u : Ω → ℝ) (hu : ∀ a, 0 ≤ u a) :
    mean u (fun a => |mean (q a) f - mean (p a) f|) ≤ 2 * mean u (fun a => tv (p a) (q a)) := by
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (ObservableMean.bias _ _ hf) (hu a)

/-- Arithmetic of the 512-circuit cancellation ratio using the archived
means before rounding, and of the printed intact-window percentage. -/
theorem loss_decimals :
    let a : ℚ := 0.20095249909332186
    let b : ℚ := 0.16406711771374793
    let d : ℚ := 0.0951553185234297
    34.85 < 100*(a-b)/(a-d) ∧ 100*(a-b)/(a-d) < 34.95 ∧
    0.36 < ((0.1004:ℚ)-0.0640)/0.1004 ∧ ((0.1004:ℚ)-0.0640)/0.1004 < 0.37 := by
  decide +kernel

/-- Two column visits per site, with eight real operations per complex
multiply-add per mask entry in the plotted proxy. -/
theorem work_units (n χ : ℕ) :
    2*n*(8*2^χ) = workEstimate n χ := by unfold workEstimate; ring

theorem budgets :
    7800000000000 * 60 = (468000000000000:ℕ) ∧
    10^18 * (365*24*60*60) = (31536000000000000000000000:ℕ) := by decide +kernel

def proxy (w : ℝ) : ℝ := 16 * 192 * (2:ℝ)^(20 + 8*w)

/-- The comparison uses k = 8 and k = 4 at n = 192. The inputs here
are outward enclosures of the two interpolated widths. -/
theorem five_orders {a b : ℝ}
    (ha : a ∈ Set.Icc (3.14:ℝ) 3.15) (hb : b ∈ Set.Icc (5.19:ℝ) 5.20) :
    10^17 < proxy a ∧ proxy a < 3*10^17 ∧
    7*10^21 < proxy b ∧ proxy b < 15*10^21 ∧
    65536 < proxy b / proxy a ∧ proxy b / proxy a < 131072 := by
  have interval (x : ℝ) (k : ℕ) (hx : (k:ℝ) < x) (hx' : x < ((k+1:ℕ):ℝ)) :
      (2:ℝ)^k < 2^x ∧ (2:ℝ)^x < 2^(k+1) := by
    simpa only [Real.rpow_natCast] using
      And.intro (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hx)
        (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hx')
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  obtain ⟨h1,h2⟩ := interval (20+8*a) 45 (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨h3,h4⟩ := interval (20+8*b) 61 (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨h5,h6⟩ := interval ((20+8*b)-(20+8*a)) 16
    (by norm_num; linarith) (by norm_num; linarith)
  have he : proxy b / proxy a = (2:ℝ)^((20+8*b)-(20+8*a)) := by
    rw [proxy,proxy,mul_div_mul_left _ _ (by norm_num),Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  rw [he,proxy,proxy,add_sub_add_left_eq_sub]
  norm_num at h1 h2 h3 h4 h5 h6
  exact ⟨by linarith,by linarith,by linarith,by linarith,h5,h6⟩

end
end Paper.ReviewIterate.Figures
