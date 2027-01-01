import Paper.ObservableCostHeader

/-!
# The scheduled estimator

Both parameters are computed from n and M by the bit program. The cast
on seed indices transports along a verified integer equality, without
copying or reordering the seed tape.
-/
set_option autoImplicit false
namespace Paper.ObservableCost

variable {X R : Type*} {A B n M : ℕ} {f : X → ℝ}
  {run : R → X × ℕ} {g : ℕ → X → OracleInput.Dyad × ℕ}

def scheduled (n M B : ℕ) (run : R → X × ℕ) (g : ℕ → X → OracleInput.Dyad × ℕ)
    (r : Fin (repetitions M) → R) : (ℤ × ℕ) × ℕ :=
  let p := header n M
  let z := estimate run p.1.1 (response B p.1.1 g)
    (fun i : Fin p.1.2 => r (Fin.cast (congrArg Prod.snd (header_spec n M).1) i))
  (z.1,p.2+z.2)

def totalBudget (A B n M : ℕ) :=
  headerCost n M +
    budget A (responseBudget B (precision n M)) (precision n M) (repetitions M)

theorem budget_le (A B n M : ℕ) :
    budget A (responseBudget B (precision n M)) (precision n M) (repetitions M)
    ≤ totalBudget A B n M :=
  Nat.le_add_left _ _

private theorem transport {α : Type*} (p q : ℕ × ℕ) (h : p = q)
    (F : ℕ → {j : ℕ} → (Fin j → R) → α) (r : Fin q.2 → R) :
    F p.1 (fun i : Fin p.2 => r (Fin.cast (congrArg Prod.snd h) i)) = F q.1 r := by
  subst q
  rfl

theorem scheduled_eq (n M B : ℕ) (run : R → X × ℕ)
    (g : ℕ → X → OracleInput.Dyad × ℕ) (r : Fin (repetitions M) → R) :
    let z := estimate run (precision n M) (response B (precision n M) g) r
    scheduled n M B run g r = (z.1,(header n M).2 + z.2) := by
  have ht := transport _ _ (header_spec n M).1
    (fun b {_} s => estimate run b (response B b g) s) r
  simp only [scheduled]
  rw [ht]

theorem scheduled_cost (h : ResponseFits f g B (precision n M)) (hf : ∀ x, |f x| ≤ 1)
    (hrun : ∀ r, (run r).2 ≤ A) (r : Fin (repetitions M) → R) :
    (scheduled n M B run g r).2 ≤ totalBudget A B n M := by
  rw [scheduled_eq]
  exact Nat.add_le_add (header_spec n M).2 (h.estimate hf hrun r).2.2.2

theorem scheduled_spec (h : ResponseFits f g B (precision n M)) (hf : ∀ x, |f x| ≤ 1)
    (hrun : ∀ r, (run r).2 ≤ A) (r : Fin (repetitions M) → R) :
    let y := scheduled n M B run g r
    let W := digits (precision n M) (repetitions M)
    (y.1.1 : ℚ) / y.1.2 =
      ObservableProgram.estimate (fun u => (run u).1) (precision n M)
        (fun x => (response B (precision n M) g x).1) r ∧
    y.1.1.natAbs < 2^W ∧ y.1.2 < 2^W ∧
    y.2 ≤ totalBudget A B n M := by
  obtain ⟨hr,ha,hb,_⟩ := h.estimate hf hrun r
  have hc := scheduled_cost h hf hrun r
  rw [scheduled_eq] at hc ⊢
  exact ⟨hr,ha,hb,hc⟩

theorem scheduled_denominator (h : ResponseFits f g B (precision n M)) (hf : ∀ x, |f x| ≤ 1)
    (hrun : ∀ r, (run r).2 ≤ A) (r : Fin (repetitions M) → R) :
    (scheduled n M B run g r).1.2 = 2^precision n M * repetitions M := by
  rw [scheduled_eq]
  exact congrArg Prod.snd (estimate_spec hrun h.cost (h.magnitude hf) r).1

end Paper.ObservableCost
