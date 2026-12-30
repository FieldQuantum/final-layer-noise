import Paper.EmpiricalObserved
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# SM S10. Recovering the direction space from parity tests

A binary matrix gives the observable directions when its annihilator consists
exactly of the nonzero Walsh coefficients. This statement also applies after
forgetting any collection of wires.
-/

set_option autoImplicit false

namespace Paper.Empirical.Binary

open Finset FinalLayer
noncomputable section

variable {I V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

omit [Fintype V] in
theorem direction_parity (s : V → F) (A : Finset V) :
    directionSign s A = 1 ↔ (∑ i ∈ A, s i) = 0 := by
  suffices directionSign s A = if (∑ i ∈ A, s i) = 0 then 1 else -1 by
    rw [this]
    split <;> simp_all
    norm_num
  induction A using Finset.induction_on with
  | empty => simp [directionSign]
  | @insert i A hi ih =>
    rw [sum_insert hi, show directionSign s (insert i A) =
      (if s i = 0 then 1 else -1) * directionSign s A by
        unfold directionSign
        rw [prod_insert hi], ih]
    rcases binary (s i) with h | h <;> rcases binary (∑ j ∈ A, s j) with g | g <;>
      norm_num [h, g, show (1 : F) + 1 = 0 by decide +kernel]

/-- Every linear functional over the two-element field is a parity test. -/
theorem parity_of_dual (φ : Module.Dual F (V → F)) :
    ∃ A : Finset V, ∀ s : V → F, φ s = ∑ i ∈ A, s i := by
  let u (i : V) : V → F := Pi.single i 1
  refine ⟨univ.filter fun i => φ (u i) ≠ 0, fun s => ?_⟩
  have hs : (∑ i, s i • u i) = s := by
    funext j
    simp [Finset.sum_apply, u, Pi.single_apply]
  conv => lhs; rw [← hs]
  rw [map_sum, sum_filter]
  apply sum_congr rfl
  intro i _
  rcases binary (φ (u i)) with h | h <;> simp [h]

theorem directions_eq_span (p : (V → Bool) → ℝ) (M : I → V → F)
    (h : ∀ A, walsh p A ≠ 0 ↔ ∀ i, directionSign (M i) A = 1) :
    directions p = Submodule.span F (Set.range M) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro s hs
    by_contra hne
    obtain ⟨φ, hφ, hM⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hne inferInstance
    obtain ⟨A, hA⟩ := parity_of_dual φ
    apply hφ
    rw [hA, ← direction_parity]
    apply hs
    rw [h]
    intro i
    rw [direction_parity, ← hA, ← Submodule.mem_bot F, ← hM]
    exact ⟨M i, Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  · rintro _ ⟨i, rfl⟩ A ha
    exact (h A).mp ha i

theorem observed_span (f : V ↪ E) (p : (E → Bool) → ℝ) (M : I → E → F)
    (h : ∀ A, walsh p A ≠ 0 ↔ ∀ i, directionSign (M i) A = 1) :
    directions (observed f p) = Submodule.span F (Set.range fun i => M i ∘ f) := by
  apply directions_eq_span
  intro A
  rw [observed_walsh, h]
  simp [directionSign, prod_map]

end
end Paper.Empirical.Binary
