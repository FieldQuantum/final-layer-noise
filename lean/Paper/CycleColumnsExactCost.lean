import Paper.CycleColumnsExact

/-!
# Arithmetic complexity of the ideal algorithm

Records in the work bound can be arbitrary, so the bound also applies
when earlier decisions determine them adaptively. The probability law and
the count use the same conditional transition, including its fair fallback.
-/

set_option autoImplicit false
namespace Paper.CycleColumns
open Finset FinalLayer Paper.Circuit Paper.Sampler Paper.CycleCircuit
open Paper.TensorChain (dim exponent_bound)
open Paper.TensorCost (dim_le_stripDim stripDim)
open Paper.OracleInput (scale rows dimensionBound dimension_le)
noncomputable section

variable {σ : ℕ → Fin 4} {L d : ℕ}
variable (U : Gates σ L d) (T : Finset (Site L)) (w : ℕ)
  (records : Site L → Site L → Bool) (outcomes : Site L → Bool)

def exactWork : ℕ := ∑ i ∈ T, (exactTransition U T w i (records i) (outcomes i)).2

theorem exactWork_bound {D : ℕ} (hD : ∀ i : Site L, dim w d i ^ 5 ≤ D) :
    exactWork U T w records outcomes ≤ L*L*(2*((L+2)*D) + 2) := by
  have hc : T.card ≤ L*L := by simpa [Site] using card_le_univ T
  unfold exactWork
  apply le_trans (b := ∑ _i ∈ T, (2*((L+2)*D) + 2))
  · apply sum_le_sum
    intro i _
    exact (exactTransition_cost U T w i (records i) (outcomes i)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (hD i))) _)
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc

theorem exactWork_exponential (hd : 1 ≤ d) :
    exactWork U T w records outcomes ≤ L*L*(2*((L+2)*2^(60*d*(w+d))) + 2) :=
  exactWork_bound U T w records outcomes (exponent_bound w hd)

theorem exact_full_history (hw : L ≤ w) (z : ↥T → Bool) :
    (∏ i ∈ T, (exactTransition U T w i (pad T z) (pad T z i)).1) =
      marginalDist (born σ L d U) T z := by
  rw [exact_row_law, AdaptiveWindow.full_history hw (born_nonneg _ _ _ U) (born_sum _ _ _ U)]

def arithmeticBudget (d K n M : ℕ) :=
  n * (2*((n+2)*dimensionBound d K n M ^ 5) + 2)

theorem arithmeticBudget_polynomial (d K : ℕ) : PolynomialIn (arithmeticBudget d K) := by
  open PolynomialIn in
  exact sites.mul (((const 2).mul
    ((sites.add (const 2)).mul ((dimension d K).pow 5))).add (const 2))

theorem exactWork_arithmeticBudget (K M : ℕ) :
    exactWork U T (rows L K M) records outcomes ≤ arithmeticBudget d K (L*L) M := by
  have h (i : Site L) : dim (rows L K M) d i ^ 5 ≤ dimensionBound d K (L*L) M ^ 5 :=
    Nat.pow_le_pow_left ((dim_le_stripDim _ _ _).trans (dimension_le L d K M)) _
  apply (exactWork_bound U T _ records outcomes h).trans
  have hn : L ≤ L*L := by nlinarith
  unfold arithmeticBudget
  gcongr

def exactLaw (U : Gates σ L d) (T : Finset (Site L)) (w : ℕ) (z : ↥T → Bool) : ℝ :=
  ∏ i ∈ T, (exactTransition U T w i (pad T z) (pad T z i)).1

/-- One polynomial, fixed before the lattice and input data. At the
full-history switch the exact law is the original retained marginal. -/
theorem S2_exact (d K : ℕ) :
    ∃ C k : ℕ, ∀ (σ : ℕ → Fin 4) (L M : ℕ) (U : Gates σ L d) (T : Finset (Site L)),
      let w := rows L K M
      exactLaw U T w = rowSampler (born σ L d U) T w ∧
      (L/4 < K*scale (L*L) M → exactLaw U T w = marginalDist (born σ L d U) T) ∧
      ∀ records outcomes, exactWork U T w records outcomes ≤ C*(L*L+M+1)^k := by
  obtain ⟨C,k,h⟩ := arithmeticBudget_polynomial d K
  refine ⟨C,k,fun _ L M U T => ⟨funext (exact_row_law U T _),?_,
    fun r s => (exactWork_arithmeticBudget U T r s K M).trans (h _ _)⟩⟩
  intro hg
  exact funext (exact_full_history U T _ (by simp [rows, not_le.mpr hg]))

end
end Paper.CycleColumns
