import Paper.ReviewDeletionConditional

/-!
# Replacing the measurements successively in S7

The measurement telescope uses the unnormalized conditional state
for every record of the other qubits.
-/
set_option autoImplicit false
namespace Paper.RouteBudget
noncomputable section
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete
open scoped Matrix.L2OpNorm

/-- The fixed channels outside the replacement set can be arbitrary. -/
theorem basis_chain {I : Type} [Fintype I] [DecidableEq I]
    (M N : I → QubitChannel) (ψ : State I) (hψ : normSqState ψ = 1)
    (S : Finset I) {δ : I → ℝ} (h : ∀ i ∈ S, ‖effect0 (N i) - effect0 (M i)‖ ≤ δ i) :
    tv (hybridNoisyBorn M ψ)
      (hybridNoisyBorn (fun i => if i ∈ S then N i else M i) ψ) ≤ ∑ i ∈ S, δ i := by
  let mix (T : Finset I) := fun i => if i ∈ T then N i else M i
  change tv _ (hybridNoisyBorn (mix S) ψ) ≤ _
  induction S using Finset.induction_on with
  | empty => simp [mix,tv]
  | @insert i S hi ih =>
    have hu : mix (insert i S) = Function.update (mix S) i (N i) := by
      funext j
      by_cases e : j = i
      · subst j; simp [mix]
      · simp [mix,e]
    have hn : ‖effect0 (N i) - effect0 (mix S i)‖ ≤ δ i := by
      simpa [mix,hi] using h i (mem_insert_self _ _)
    obtain ⟨hc,hcost,he⟩ :=
      BasisTrace.Conditional.conditional_tv i (mix S) ψ hψ (N i) hn
    rw [hu,sum_insert hi]
    refine (tv_triangle _ (hybridNoisyBorn (mix S) ψ) _).trans ?_
    rw [add_comm (δ i)]
    refine add_le_add (ih fun j hj => h j (mem_insert_of_mem hj)) ?_
    have hbound := hc.le.trans (hcost.trans_eq he)
    unfold tv at hbound ⊢
    simpa only [abs_sub_comm] using hbound

end
end Paper.RouteBudget
