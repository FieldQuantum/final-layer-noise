import Paper.ReviewS8squareCyclicHistory

/-!
# The success indicator and its weight on every nonzero midpoint record
-/

set_option autoImplicit false
namespace Paper.ReviewSlide.Box
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {L d K : ℕ} (B : Box L d K)


variable {σ : ℕ → Fin 4}

theorem middle_source (σ : ℕ → Fin 4) {U H : Labels} (hu : U ⊆ B.points) (hh : H ⊆ B.points)
    (hp : 0 < B.scheduledMiddle σ U H) :
    ∃ A ⊆ U, ∃ a ∈ Coins.paths [] (B.scheduledHigh σ) A, a.cur = H := by
  have he : ∀ e ∈ B.scheduledHigh σ, e.1 ∈ B.points ∧ e.2 ∈ B.points := by
    intro e he
    have hi := scheduledInsideAll σ _ _ _ _ _ e (List.mem_reverse.mp he)
    exact ⟨hi.1,hi.2.1⟩
  rw [scheduledMiddle,Coins.endpoint hu _ he H hh] at hp
  apply Classical.byContradiction
  intro hn
  have hz (A : Labels) (hA : A ∈ U.powerset) :
      ((Coins.paths [] (B.scheduledHigh σ) A).map fun a =>
        (2/5:ℝ)^Coins.changes (B.scheduledHigh σ) a * (if a.cur = H then 1 else 0)).sum = 0 := by
    have hsum (xs : List GroupBranch) (hs : ∀ a ∈ xs, a.cur ≠ H) :
        (xs.map fun a =>
          (2/5:ℝ)^Coins.changes (B.scheduledHigh σ) a * (if a.cur = H then 1 else 0)).sum = 0 := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        have hne := hs _ List.mem_cons_self
        simp only [List.map_cons,List.sum_cons,if_neg hne,mul_zero,zero_add,ih (fun b hb => hs _ (List.mem_cons_of_mem a hb))]
    exact hsum _ (fun a ha heq => hn ⟨A,mem_powerset.mp hA,a,ha,heq⟩)
  rw [sum_eq_zero hz,mul_zero] at hp
  exact (lt_irrefl _) hp

/-- The weight times the success indicator is bounded on every low-interval record. -/
theorem coin_payoff (hσ : DepthGeometry.Cyclic σ) (h : Regime L d K)
    {H : Labels} (hh : H ⊆ B.allowed.image siteToPoint)
    {a b : GroupBranch} (ha : a ∈ Coins.paths [] (B.scheduledHigh σ) H)
    (hb : b ∈ Coins.paths [] (B.scheduledLow σ) a.cur) :
    (4/5:ℝ)^Coins.changes (B.scheduledLow σ) b * (if B.reaches b.cur then 1 else 0) ≤
      (4/5:ℝ)^((1/512:ℝ)*d*B.k) := by
  by_cases hend : B.reaches b.cur
  · rw [if_pos hend,mul_one,←Real.rpow_natCast]
    have hc := B.coin_changes hσ h hh ha hb hend
    have hd := h.hd
    have h₁ : d ≤ 16*(d/8) := by omega
    have h₂ : d*B.k ≤ 512*Coins.changes (B.scheduledLow σ) b := by
      nlinarith [Nat.mul_le_mul_right B.k h₁]
    have h₃ : (d:ℝ)*B.k ≤ 512*(Coins.changes (B.scheduledLow σ) b:ℝ) := by exact_mod_cast h₂
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  rw [if_neg hend,mul_zero]
  positivity


end
end Paper.ReviewSlide.Box
