import Paper.ObservableCostMachine
import Paper.CycleColumnsPolynomial

/-!
# A uniform polynomial for S7

The cost of a seeded sample is an arbitrary polynomial in n and M.
The second assumption bounds each response service and its encoded fields.
All constants are uniform in the seed tape and in the value of a reply.
-/
set_option autoImplicit false
namespace Paper.ObservableCost
open Paper.CycleColumns PolynomialIn

variable {A B b m : ℕ → ℕ → ℕ}

theorem digits_polynomial (hb : PolynomialIn b) (hm : PolynomialIn m) :
    PolynomialIn (fun n M => digits (b n M) (m n M)) :=
  hb.add (((hm.mono (f := fun n M => (m n M).log2) (fun _ _ => Nat.log2_le_self _))).add
    (const 2))

theorem budget_polynomial (hA : PolynomialIn A) (hB : PolynomialIn B)
    (hb : PolynomialIn b) (hm : PolynomialIn m) :
    PolynomialIn (fun n M => budget (A n M) (B n M) (b n M) (m n M)) := by
  have hw := digits_polynomial hb hm
  have hs := (hA.add hB).add ((const 512).mul ((hw.add (const 1)).pow 2))
  exact (hm.mul hs).add ((const 512).mul (((hb.add hm).add (const 3)).pow 2))

theorem response_polynomial (hB : PolynomialIn B) (hb : PolynomialIn b) :
    PolynomialIn (fun n M => responseBudget (B n M) (b n M)) :=
  hB.add ((const 16384).mul ((((hb.add hB).add (const 6)).add (const 1)).pow 2))

theorem precision_polynomial : PolynomialIn precision :=
  ((((sites.mul ((const 512).mul accuracy)).add (const 1)).add (const 4))).mono
    (fun n M => Nat.add_le_add_right (OracleInput.scale_le n (512*M)) 4)

theorem repetitions_polynomial : PolynomialIn (fun _ M => repetitions M) :=
  (const 4).mul (accuracy.pow 2)

theorem header_polynomial : PolynomialIn headerCost :=
  (const 2048).mul (((((sites.add ((const 2).mul accuracy)).add (const 16)).add
    (const 1))).pow 2)

theorem total_polynomial (hA : PolynomialIn A) (hB : PolynomialIn B) :
    PolynomialIn (fun n M => totalBudget (A n M) (B n M) n M) :=
  header_polynomial.add (budget_polynomial hA (response_polynomial hB precision_polynomial)
    precision_polynomial repetitions_polynomial)

/-- Explicit service model with coefficients before the input instance. -/
def allowance (C k n M : ℕ) := C * (n + (precision n M + 1) + 1)^k

theorem allowance_polynomial (C k : ℕ) : PolynomialIn (allowance C k) :=
  (const C).mul (((sites.add (precision_polynomial.add (const 1))).add (const 1)).pow k)

theorem service_polynomial (hA : PolynomialIn A) (C k : ℕ) :
    PolynomialIn (fun n M => totalBudget (A n M) (allowance C k n M) n M) :=
  total_polynomial hA (allowance_polynomial C k)

/-- The polynomial is chosen before the string and seed types, programs,
observable, or sampled strings. -/
theorem uniform_polynomial (hA : PolynomialIn A) (hB : PolynomialIn B) :
    ∃ C k : ℕ, ∀ (n M : ℕ) {X R : Type*} (run : R → X × ℕ) (f : X → ℝ)
      (g : ℕ → X → OracleInput.Dyad × ℕ),
      ResponseFits f g (B n M) (precision n M) → (∀ x, |f x| ≤ 1) →
      (∀ r, (run r).2 ≤ A n M) → ∀ r : Fin (repetitions M) → R,
      (scheduled n M (B n M) run g r).2 ≤ C*(n+M+1)^k := by
  obtain ⟨C,k,h⟩ := total_polynomial hA hB
  exact ⟨C,k,fun n M _ _ _ _ _ hg hf hr r =>
    (scheduled_cost hg hf hr r).trans (h n M)⟩

end Paper.ObservableCost
