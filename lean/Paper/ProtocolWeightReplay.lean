import Paper.ProtocolWeightCommon

/-!
# SM S9. A normalized common run for the displayed TV sample counts

For any of the three patch designs the same run reports both mean
conditional TV and a sampled linear XEB estimate. Each uses its own
normalization. The weighted TV observation bounds the modeled TV in
expectation. This makes no assertion about a particular random seed.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Coupled

open Finset Paper.Circuit Paper.ObservableMean Paper.Empirical.Patch
open Paper.RouteEstimates.Sycamore Paper.ProtocolWeight.Multi FinalLayer
noncomputable section

variable {L B : ℕ} {m : Fin 41 → ℕ} {d : Fin 41}
  {R : Type} [Fintype R] [DecidableEq R] {I V : R → Type}
  [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]
  (M : ∀ r, Device (A r)) (G : ∀ r, Schedule (A r) (M r).layer (V r))
  (loc : ∀ r, V r ↪ Site L) (w : ℕ) (e₀ e₁ : Rates V)

theorem replay (h : ∀ r i, 0 ≤ e₀ r i ∧ 0 ≤ e₁ r i ∧ e₀ r i + e₁ r i ≤ 1)
    (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth)
    (ht : (Fintype.card R = 4 ∧ w = 3 ∧ B = 32 ∧ m d = 50000) ∨
          (Fintype.card R = 4 ∧ w = 6 ∧ B = 4 ∧ m d = 50000) ∨
          (Fintype.card R = 3 ∧ w = 5 ∧ B = 4 ∧ m d = 100000)) :
    let γ := fun r => discard (e₀ r) (e₁ r)
    let q := fun r => fillZero (e₀ r) (e₁ r)
    let u := run M G loc w γ q B m
    let law := original (plans M)
    (∀ a, 0 ≤ u a) ∧ (∑ a, u a = 1) ∧
    mean u (tvReport M G loc w B m d) = targetTV M G loc w γ d ∧
    mean u (xebReport M G B m d) =
      (∏ r, (M r).targetXEB (G r) (loc r) w (γ r) (q r) d) ∧
    tv (push law (fun x => target (atCut M G d x) γ q))
        (push law (fun x => sample (atCut M G d x) loc γ q w)) ≤
      mean u (tvReport M G loc w B m d) := by
  intro γ q u law
  have hγ : ∀ r i, γ r i ∈ Set.Icc (0:ℝ) 1 := fun r i => (assignment_bounds (h r) i).1
  have hq : ∀ r i, q r i ∈ Set.Icc (0:ℝ) 1 := fun r i => (assignment_bounds (h r) i).2
  have hB : 0 < B := by omega
  have hm : 0 < m d := by omega
  obtain ⟨hu,su⟩ := run_normalized M G loc w γ q hγ hq B m
  have ht' := tv_mean M G loc w γ q hq hG hd hB hm
  exact ⟨hu,su,ht',xeb_mean M G loc w γ q hq hG hd hB hm,
    (tv_bound M G loc w hG hd hB hm e₀ e₁ h).trans_eq
      ((tv_prefix M G loc w γ hG hd hB hm).trans ht'.symm)⟩

end
end Paper.ProtocolWeight.Coupled
