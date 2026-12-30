import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Numerical consequences of the resource model, main Figure 4 and SM S10

All printed decimal inputs below are exact rational numbers. The logical
crossing, measured times, fitted slopes and suppression factor are empirical
inputs. This file verifies consequences of the stated model only.
-/

set_option autoImplicit false
namespace Paper.Empirical

/-- The per-cycle target model at odd distance d. -/
def cycleRate (Λ : ℚ) (d : ℕ) : ℚ := (3 / 100) / Λ ^ ((d + 1) / 2)

/-- A two-qubit gate uses d cycles in the Figure 4(c) estimate. -/
def gateRate (Λ : ℚ) (d : ℕ) : ℚ := d * cycleRate Λ d

def physicalQubits (n d : ℕ) : ℕ := n * (2 * d ^ 2)

/-- Both the threshold and the minimality constraint use odd distances ≥ 3. -/
def firstDistance (cost : ℕ → ℚ) (target : ℚ) (d : ℕ) : Prop :=
  3 ≤ d ∧ Odd d ∧ cost d ≤ target ∧
    ∀ e : ℕ, 3 ≤ e → Odd e → e < d → target < cost e

theorem cycle_step {Λ : ℚ} (hΛ : 0 < Λ) (d : ℕ) :
    Λ * cycleRate Λ (d + 2) = cycleRate Λ d := by
  have h : (d + 2 + 1) / 2 = (d + 1) / 2 + 1 := by omega
  rw [cycleRate, cycleRate, h, pow_succ, ← div_div, mul_div_cancel₀ _ hΛ.ne']

/-- Once Λ ≥ 5/3, the additional gate cycles cannot outweigh suppression
when increasing an odd distance by two from d ≥ 3. -/
theorem gate_step {Λ : ℚ} (hΛ : 5 / 3 ≤ Λ) {d : ℕ} (hd : 3 ≤ d) :
    gateRate Λ (d + 2) ≤ gateRate Λ d := by
  have hΛ₀ : 0 < Λ := by linarith
  have hc : 0 ≤ cycleRate Λ (d + 2) := div_nonneg (by norm_num) (pow_nonneg hΛ₀.le _)
  have hd' : (3 : ℚ) ≤ d := by exact_mod_cast hd
  unfold gateRate
  rw [← cycle_step hΛ₀ d, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hc
  push_cast
  nlinarith

theorem gate_antitone {Λ : ℚ} (hΛ : 5 / 3 ≤ Λ)
    {d e : ℕ} (hd : 3 ≤ d) (hdo : Odd d) (heo : Odd e) (hle : d ≤ e) :
    gateRate Λ e ≤ gateRate Λ d := by
  obtain ⟨i, rfl⟩ := hdo
  obtain ⟨j, rfl⟩ := heo
  have hij : i ≤ j := by omega
  clear hle
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega]
    exact (gate_step hΛ (by omega : 3 ≤ 2 * j + 1)).trans ih

/-- A certificate using only two adjacent odd distances. -/
theorem first_gate {Λ p : ℚ} (hΛ : 5 / 3 ≤ Λ) {d : ℕ} (hd : 3 ≤ d) (hdo : Odd d)
    (hprev : p < gateRate Λ d) (hnext : gateRate Λ (d + 2) ≤ p) :
    firstDistance (gateRate Λ) p (d + 2) := by
  have ho : Odd (d + 2) := by
    obtain ⟨i, hi⟩ := hdo
    exact ⟨i + 1, by omega⟩
  refine ⟨by omega, ho, hnext, fun e he heo hlt =>
    hprev.trans_le (gate_antitone hΛ he heo hdo ?_)⟩
  obtain ⟨i, hi⟩ := hdo
  obtain ⟨j, hj⟩ := heo
  omega

/-- Main text. The two answers are unchanged throughout the interval from
the displayed crossing to the fitted 0.255/n target at n=4096. -/
theorem surface_4096 {p : ℚ} (hp : 6 / 100000 ≤ p) (hp' : p ≤ (255 / 1000) / 4096) :
    firstDistance (gateRate (214 / 100)) p 25 ∧ physicalQubits 4096 25 = 5120000 ∧
    firstDistance (gateRate 10) p 7 ∧ physicalQubits 4096 7 = 401408 := by
  refine ⟨first_gate (d := 23) (by norm_num) (by decide) ⟨11, rfl⟩
    (hp'.trans_lt ?_) (le_trans ?_ hp), by decide,
    first_gate (d := 5) (by norm_num) (by decide) ⟨2, rfl⟩
      (hp'.trans_lt ?_) (le_trans ?_ hp), by decide⟩
  all_goals decide +kernel

theorem surface_crossing :
    firstDistance (gateRate (214 / 100)) (6 / 100000) 25 ∧
    firstDistance (gateRate 10) (6 / 100000) 7 := by
  have h := surface_4096 le_rfl (by decide +kernel)
  exact ⟨h.1, h.2.2.1⟩

theorem surface_fitted :
    firstDistance (gateRate (214 / 100)) ((255 / 1000) / 4096) 25 ∧
    firstDistance (gateRate 10) ((255 / 1000) / 4096) 7 := by
  have h := surface_4096 (by decide +kernel) le_rfl
  exact ⟨h.1, h.2.2.1⟩

/-- The readout-only comparison uses one cycle instead of d cycles. -/
theorem readout_4096 :
    firstDistance (cycleRate 10) ((145 / 100) / 4096) 3 ∧
    physicalQubits 4096 3 = 73728 :=
  ⟨⟨le_rfl, ⟨1, rfl⟩, by decide +kernel, fun _ he _ hlt => (not_lt_of_ge he hlt).elim⟩,
    by decide⟩

def complexBytes (χ : ℕ) : ℕ := 16 * 2 ^ χ

/-- A complex128 value occupies sixteen bytes. The claims concern the
running left environment alone. -/
theorem storage :
    complexBytes 24 = 256 * 1024 ^ 2 ∧ complexBytes 32 = 64 * 1024 ^ 3 ∧
    32 * 1024 ^ 3 < complexBytes 32 ∧ complexBytes 26 = 1024 ^ 3 ∧
    complexBytes 27 = 2 * 1024 ^ 3 := by decide +kernel

def workEstimate (n χ : ℕ) : ℕ := 16 * n * 2 ^ χ

theorem work_growth (n χ extra : ℕ) :
    workEstimate n (χ + extra) = workEstimate n χ * 2 ^ extra := by
  rw [workEstimate, workEstimate, pow_add, ← mul_assoc]

/-- Input units are milliseconds per scalar contraction. Two contractions
per site, with the same proxy used for all targets. -/
def minutes (n : ℕ) (scalarMs : ℚ) : ℚ := n * (2 * scalarMs) / 60000

theorem independent_strips (L : ℕ) (t₀ α : ℚ) :
    minutes (L^2) ((t₀ + α * L) / 2) =
      ((L : ℚ)^2 * t₀ + α * (L : ℚ)^3) / 60000 := by
  unfold minutes
  push_cast
  ring

/-- Unit conversions and the two-cutoff interpretation of the 192-site
illustration. Neither printed decimal gamma is an exact fixed-size mask. -/
theorem reported_masks :
    ((4 : ℚ) / 192 - 2 / 100 = 1 / 1200) ∧
    ((8 : ℚ) / 192 - 4 / 100 = 1 / 600) ∧
    (∀ k : ℕ, (k : ℚ) / 192 ≠ 2 / 100 ∧ (k : ℚ) / 192 ≠ 4 / 100) := by
  refine ⟨by decide +kernel, by decide +kernel, fun k => ?_⟩
  constructor <;> intro h
  · have h₁ : 3 < k := by exact_mod_cast (show (3 : ℚ) < k by linarith)
    have h₂ : k < 4 := by exact_mod_cast (show (k : ℚ) < 4 by linarith)
    omega
  · have h₁ : 7 < k := by exact_mod_cast (show (7 : ℚ) < k by linarith)
    have h₂ : k < 8 := by exact_mod_cast (show (k : ℚ) < 8 by linarith)
    omega

end Paper.Empirical
