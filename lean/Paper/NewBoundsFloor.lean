import Paper.SquareFarDepol
import Paper.CycleCircuit

/-!
# Overlap with the ideal distribution at bounded mean loss

When a bit is replaced by a fair bit it may still be unchanged. Keeping
this diagonal contribution gives a bound even at replacement rate one.
No lower bound on the size of the grid is needed.
-/
set_option autoImplicit false
namespace Paper.NewBounds
open Real Finset FinalLayer
open Paper.Circuit Paper.CycleCircuit Paper.ChannelsConcrete Paper.SquareFar
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {γ H : ℝ}

theorem no_flip (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) {n : ℕ} (hH : (n : ℝ)*γ ≤ H) :
    exp (-H) ≤ (1 - γ/2)^n := by
  have h : exp (-γ) ≤ 1 - γ/2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos γ)]
    have hprod := mul_le_mul_of_nonneg_right (add_one_le_exp γ)
      (show 0 ≤ 1 - γ/2 by linarith)
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  calc
    exp (-H) ≤ exp (↑n * (-γ)) := exp_le_exp.mpr (by simpa using neg_le_neg hH)
    _ = exp (-γ)^n := exp_nat_mul (-γ) n
    _ ≤ (1 - γ/2)^n := pow_le_pow_left₀ (exp_pos _).le h n

theorem depol_floor (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (hH : (Fintype.card V : ℝ)*γ ≤ H)
    {p : (V → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (x : V → Bool) :
    exp (-H) * p x ≤ depol γ p x := by
  have hd : (∏ v, depBit γ (x v) (x v)) = (1 - γ/2)^(Fintype.card V) := by
    simp [depBit_eq]
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (no_flip h₀ h₁ hH) (hp x)).trans ?_
  rw [← hd, depol, push]
  exact single_le_sum (f := fun y => p y * ∏ v, depBit γ (y v) (x v))
    (fun y _ => mul_nonneg (hp y) (prod_nonneg fun _ _ => (depBit_stochastic h₀ h₁).1 _ _))
    (mem_univ x)

theorem noisy_floor (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1) (hH : (Fintype.card V : ℝ)*γ ≤ H)
    (ψ : State V) (x : V → Bool) :
    exp (-H) * bornProb ψ x ≤ noisyBorn (depolarizingChannel γ h₀ h₁) ψ x := by
  rw [noisyBorn_depolarizing]
  exact depol_floor h₀ h₁ hH (bornProb_nonneg ψ) x

theorem cycle_floor {σ : ℕ → Fin 4} {L d : ℕ} (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hH : (↑(L*L) : ℝ)*γ ≤ H) (U : Gates σ L d) (x : Site L → Bool) :
    exp (-H) * born σ L d U x ≤
      noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d U) x := by
  exact noisy_floor h₀ h₁ (by simpa [Site] using hH) (state σ L d U) x

end
end Paper.NewBounds
