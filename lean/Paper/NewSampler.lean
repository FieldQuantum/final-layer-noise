import Paper.NewBasic
import Paper.NewLogScale

/-!
# arXiv Theorem 2 for the direct binary sampler

The width rule and the polynomial bound are chosen before the target
accuracy. Only the coefficient multiplying log (1/ε) depends on the
accuracy or an upper cap for it. The implementation reads an accuracy
stream. None of the real-valued thresholds is evaluated by the sampler.
-/

set_option autoImplicit false
namespace Paper.NewSampler
open Real Paper.CyclePrecision
open Paper.DepthGeometry (Cyclic)
open Paper.NewBasic (Actual actual_of_binary)
open Paper.NewLogScale (coefficient)
variable {d K : ℕ} {Z : ℝ}

/-- The program, the width coefficient and the cost polynomial are the
same under the two rates of Theorem 2 and the rate of Theorem 1. -/
def Rates (d K T j B q : ℕ) (Z : ℝ) : Prop :=
  (∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
      Z * log (↑(L*L)/ε) / ↑(L*L) ≤ γ → Actual d K T j B q σ L γ ε) ∧
  (∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
      Z * log (2/ε) / ↑(L*L) ≤ γ → Actual d K T j B q σ L γ ε) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 →
    0 < coefficient Z ε ∧ coefficient Z ε * log (1/ε) = Z * log (2/ε) ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ : ℝ), 1 ≤ L →
      coefficient Z ε * log (1/ε) / ↑(L*L) ≤ γ → Actual d K T j B q σ L γ ε) ∧
  ∀ a : ℝ, 0 < a → a < 1 → 0 < coefficient Z a ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ a →
      coefficient Z a * log (1/ε) / ↑(L*L) ≤ γ → Actual d K T j B q σ L γ ε

theorem of_binary (hZ : 0 < Z) (h : Article.BinaryGuarantee d K Z) :
    ∀ T j : ℕ, ∃ B q : ℕ, Rates d K T j B q Z := by
  intro T j
  obtain ⟨B,q,hp⟩ := actual_of_binary h T j
  refine ⟨B,q,?_,?_,?_,?_⟩
  · intro σ hσ L γ ε hL he he' hr
    exact hp hσ L γ ε hL he he' (Or.inr hr)
  · intro σ hσ L γ ε hL he he' hr
    have hn : (0 : ℝ) < ↑(L*L) := Nat.cast_pos.mpr (Nat.mul_pos hL hL)
    apply hp hσ L γ ε hL he he'
    left
    rw [mul_comm _ γ]
    exact (div_le_iff₀ hn).mp hr
  · intro ε he he'
    obtain ⟨hc,hce⟩ := NewLogScale.fixed hZ he he'
    refine ⟨hc,hce,?_⟩
    intro σ hσ L γ hL hr
    exact hp hσ L γ ε hL he he'.le
      (NewLogScale.sufficient_fixed hZ he he' (Nat.mul_pos hL hL) hr)
  · intro a ha ha'
    refine ⟨(NewLogScale.capped hZ ha ha').1,?_⟩
    intro σ hσ L γ ε hL he hea hr
    exact hp hσ L γ ε hL he (hea.trans ha'.le)
      (NewLogScale.sufficient_capped hZ ha ha' he hea (Nat.mul_pos hL hL) hr)

/-- The constants precede the service complexity parameters and all the rates. -/
theorem shared (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ T j : ℕ, ∃ B q : ℕ, Rates d K T j B q Z := by
  obtain ⟨K,Z,hK,hZ,h⟩ := Article.binary_accuracy hd
  exact ⟨K,Z,hK,hZ,of_binary hZ h⟩

/-- The supplement's uniform rate holds up to and including ε = 1. -/
theorem uniform (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 →
      Z * log (2/ε) / ↑(L*L) ≤ γ → Actual d K T j B q σ L γ ε := by
  obtain ⟨K,Z,hK,hZ,h⟩ := shared hd
  refine ⟨K,Z,hK,hZ,fun T j => ?_⟩
  obtain ⟨B,q,hp⟩ := h T j
  exact ⟨B,q,hp.2.1⟩

/-- The main text fixes the tolerance. The displayed coefficient is
independent of the lattice, matching schedule and noise rate. -/
theorem fixed (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    0 < coefficient Z ε ∧ coefficient Z ε * log (1/ε) = Z * log (2/ε) ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ : ℝ), 1 ≤ L →
      coefficient Z ε * log (1/ε) / ↑(L*L) ≤ γ → Actual d K T j B q σ L γ ε := by
  obtain ⟨K,Z,hK,hZ,h⟩ := shared hd
  refine ⟨K,Z,hK,hZ,fun T j => ?_⟩
  obtain ⟨B,q,hp⟩ := h T j
  exact ⟨B,q,hp.2.2.1⟩

/-- A single coefficient in front of log (1/ε) works over the whole
interval (0,a] once its upper endpoint a < 1 has been chosen. -/
theorem capped (hd : 550 ≤ d) :
    ∃ (K : ℕ) (Z : ℝ), 0 < K ∧ 0 < Z ∧ ∀ T j : ℕ, ∃ B q : ℕ,
    ∀ a : ℝ, 0 < a → a < 1 → 0 < coefficient Z a ∧
    ∀ {σ : ℕ → Fin 4}, Cyclic σ →
    ∀ (L : ℕ) (γ ε : ℝ), 1 ≤ L → 0 < ε → ε ≤ a →
      coefficient Z a * log (1/ε) / ↑(L*L) ≤ γ → Actual d K T j B q σ L γ ε := by
  obtain ⟨K,Z,hK,hZ,h⟩ := shared hd
  refine ⟨K,Z,hK,hZ,fun T j => ?_⟩
  obtain ⟨B,q,hp⟩ := h T j
  exact ⟨B,q,hp.2.2.2⟩

end Paper.NewSampler
