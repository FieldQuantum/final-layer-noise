import Paper.NewCost

/-!
# S2. Cost without a loss hypothesis and pointwise full history

The supplied integer width has its own header. The estimate below applies
even when the expected loss is too small to invoke a window error bound.
The full-history case retains the dyadic approximation and mask errors.
-/
set_option autoImplicit false
namespace Paper.NewCost
open Finset Real FinalLayer Paper.Circuit Paper.CycleCircuit
open Paper.CyclePrecision Paper.ChannelsConcrete Paper.Sampler
open Paper.OracleInput (allowance rows coin_budget totalBudget service_polynomial)
open Paper.NewMethods (printed)
noncomputable section

variable {σ : ℕ → Fin 4} {d L T j K M w : ℕ} {Z ε γ : ℝ}

/-- Account for the control and cache under the actual zero proposal,
then charge the supplied strip against the majorizing integer program. -/
theorem supplied_cost {U : Gates σ L d} {o : Service σ L d}
    (ho : o.Model U γ T j) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (hw : w ≤ rows L K M) (s : Tape L M) :
    let n := L*L
    let a := allowance d T j n M
    (OperationalCost.run o 0 M (some w) s).2 ≤
      3 * (totalBudget d 0 a n M + totalBudget d K a n M) := by
  intro n a
  have hb : (Methods.invokeWidth o w M s).2 ≤ totalBudget d K a n M := by
    rw [Methods.invokeWidth_eq ho h₀ h₁]
    exact (Nat.le_add_left _ _).trans (ArticleWindow.filled_cost (ho.supplied M) hw s)
  have ht : Methods.timeWidth o w M s ≤ o.time 0 M s + (Methods.invokeWidth o w M s).2 :=
    Nat.add_le_add (Nat.le_add_right _ (o.invoke 0 M s).2) le_rfl
  exact (OperationalCost.supplied_simulates o w M s).2.trans (Nat.mul_le_mul_left 3
    (ht.trans (Nat.add_le_add (ho.time_le h₀ h₁ 0 M s) hb)))

/-- Only the upper comparison of the two widths is needed here. -/
theorem printed_le (hZ : 0 < Z) (hL : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hm : 1 ≤ ε*M) : printed L Z ε ≤ rows L ⌈2*Z⌉₊ M := by
  have hz : NewMethods.Multiplier (1/2) (1/Z) Z := by
    intro x _ _
    rw [show (4:ℝ)*(1/2) = 2 by norm_num, one_div Z, div_inv_eq_mul, mul_comm]
  exact (NewMethods.sandwich hZ hz hL he he' hm).2.1

/-- At fixed depth and multiplier the cost is polynomial for arbitrary
schedules and all rates. Any supplied reciprocal in this bracket works. -/
theorem every_tape (d T j : ℕ) (hZ : 0 < Z) :
    ∃ B q : ℕ, ∀ {σ : ℕ → Fin 4} {L M : ℕ} {γ ε : ℝ}
      (U : Gates σ L d) (o : Service σ L d), o.Model U γ T j →
      0 ≤ γ → γ ≤ 1 → 1 ≤ L → 0 < ε → ε ≤ 1 → 1 ≤ ε*M → (M:ℝ) ≤ 2/ε →
      ∀ s : Tape L M, let w := printed L Z ε
      ((OperationalCost.run o 0 M (some w) s).2 : ℝ) ≤
        B * (↑(L*L) + 2/ε + 1)^q := by
  obtain ⟨B,q,h⟩ := (Paper.CycleColumns.PolynomialIn.const 3).mul
    ((service_polynomial d 0 T j).add (service_polynomial d ⌈2*Z⌉₊ T j))
  refine ⟨B,q,?_⟩
  intro σ L M γ ε U o ho h₀ h₁ hL he he' hl hu s w
  have ht := (supplied_cost ho h₀ h₁ (printed_le hZ hL he he' hl) s).trans (h (L*L) M)
  refine ((Nat.cast_le (α := ℝ)).mpr ht).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  gcongr

/-- At the full-history switch the same supplied-width loop gives a
pointwise finite-precision guarantee even at zero loss. -/
theorem full_history {U : Gates σ L d} {o : Service σ L d}
    (ho : o.Model U γ T j) (h₀ : 0 ≤ γ) (h₁ : γ ≤ 1)
    (he : 0 < ε) (hm : 1 ≤ ε*M) (hw : printed L Z ε = L) :
    tv (noisyBorn (depolarizingChannel γ h₀ h₁) (state σ L d U))
      (LabelWords.empirical (fun s : Tape L M =>
        (OperationalCost.run o 0 M (some (printed L Z ε)) s).1)) ≤ ε/2 := by
  rw [hw, (OperationalCost.laws o 0 M).2.2 L, RouteCostModel.supplied_law ho h₀ h₁]
  apply (ArticleWindow.after_le (ho.supplied M) le_rfl h₀ h₁).trans
  have hex (S : Finset (Site L)) :=
    AdaptiveWindow.full_history le_rfl (born_nonneg σ L d U) (born_sum σ L d U) S
  have hz : retainedTV σ L d L γ U = 0 := by simp [retainedTV, hex, tv]
  rw [hz, zero_add]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num)
    (by positivity)) (by positivity)).trans (coin_budget (L*L) he hm)

end
end Paper.NewCost
