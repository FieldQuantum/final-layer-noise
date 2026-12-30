import Paper.ProtocolWeightDistance
import Paper.ProtocolWeightScores

/-!
# SM S9. Instantiating the weighted sampling identities

The TV designs use 32 or four full-depth conditional trajectories.
The XEB formula here concerns the sampled-output design and permits
any positive number of output samples. The identities concern the
means of the indicated experiments, independently of the random seeds.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight

open Finset Paper.Circuit Paper.ObservableMean Paper.Empirical.Patch
open Paper.RouteEstimates Paper.RouteEstimates.Sycamore
noncomputable section

variable {L B : ℕ} {m n : Fin 41 → ℕ} {d : Fin 41}
  {R : Type} [Fintype R] [DecidableEq R] {I V : R → Type}
  [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
  [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  {A : ∀ r, I r → Type} [∀ r i, Fintype (A r i)] [∀ r i, DecidableEq (A r i)]
  (M : ∀ r, Device (A r)) (G : ∀ r, Schedule (A r) (M r).layer (V r))
  (loc : ∀ r, V r ↪ Site L) (w : ℕ) (γ q : Rates V)

theorem scores_normalized (hγ : ∀ r i, γ r i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ r i, q r i ∈ Set.Icc (0:ℝ) 1) (B : ℕ) (n : Fin 41 → ℕ) :
    (∀ a, 0 ≤ scoreLaw M G loc w γ q B n a) ∧
      (∑ a, scoreLaw M G loc w γ q B n a) = 1 := by
  have h (r) := (M r).normalized (G r) (loc r) w (hγ r) (hq r) B n
  exact ⟨nonneg_product (fun r => (h r).1),sum_product (fun r => (h r).2)⟩

theorem displayed (hq : ∀ r i, q r i ∈ Set.Icc (0:ℝ) 1)
    (hG : ∀ r, (M r).TerminalZ (G r)) (hd : ∀ r, d ≤ (M r).depth)
    (ht : (Fintype.card R = 4 ∧ w = 3 ∧ B = 32 ∧ m d = 50000) ∨
          (Fintype.card R = 4 ∧ w = 6 ∧ B = 4 ∧ m d = 50000) ∨
          (Fintype.card R = 3 ∧ w = 5 ∧ B = 4 ∧ m d = 100000)) (hn : 0 < n d) :
    mean (distanceLaw M G loc w γ B m) (distanceScore M G loc w B m d) =
        targetTV M G loc w γ d ∧
    mean (scoreLaw M G loc w γ q B n) (patchScore M G B n d) =
        ∏ r, (M r).targetXEB (G r) (loc r) w (γ r) (q r) d := by
  have hB : 0 < B := by omega
  exact ⟨tv_prefix M G loc w γ hG hd hB (by omega),
    product_prefix M G loc w γ q hq hG hd hB hn⟩

end
end Paper.ProtocolWeight
