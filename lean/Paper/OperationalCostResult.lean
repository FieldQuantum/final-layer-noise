import Paper.OperationalCostData
import Paper.RouteCostModelSampling

/-!
# End-to-end simulation in the indexed cost model

The direct loops preserve the three finite output laws used in
`RouteCostModel.physical`. Together with `run_data` and `keep_data`
this identifies the data determining those laws. Only the scalar
prefactor of the bit-time bound changes. These comparisons are uniform
over all legal answers, retained sets and individual random tapes.
-/

set_option autoImplicit false
namespace Paper.OperationalCost
open Finset Real FinalLayer Paper.Circuit Paper.CycleCircuit Paper.CyclePrecision
open Paper.OracleInput (rows)

variable {σ : ℕ → Fin 4} {L d : ℕ} {C c : ℝ}

theorem laws (o : Service σ L d) (K M : ℕ) :
    (∀ T : Finset (Site L), LabelWords.empirical (fun s : KeptTape T M =>
      (keep o K M T s).1) = o.retainedLaw K M T) ∧
    LabelWords.empirical (fun s : Tape L M => (run o K M none s).1) = o.distribution K M ∧
    ∀ u : ℕ, LabelWords.empirical (fun s : Tape L M => (run o 0 M (some u) s).1) =
      RouteCostModel.suppliedLaw o u M := by
  refine ⟨fun T => ?_,?_,fun u => ?_⟩
  · simp only [fun s => (keep_simulates o K M T s).1]
    rfl
  · simp only [fun s => (run_simulates o K M s).1]
    rfl
  · simp only [fun s => (supplied_simulates o u M s).1]
    rfl

private theorem scale {α : Type} {a b : α × ℕ} {B n q e : ℕ} (h : Simulates a b)
    (ht : b.2 ≤ B*(n+1)^q*2^e) : a.2 ≤ 3*B*(n+1)^q*2^e := by
  exact (h.2.trans (Nat.mul_le_mul_left _ ht)).trans_eq (by ring)

/-- Only the gate service is required for a supplied retained set.
In the full-output case the integer width can be computed from the
input size and accuracy or supplied directly. No expected-time or
almost-everywhere condition appears in this bound. -/
theorem service_bound (hC : 1 ≤ C) (hc : 0 < c) (hd : 1 ≤ d) (K T j : ℕ) :
    ∃ B q : ℕ, ∀ (σ : ℕ → Fin 4) (L : ℕ) (γ ε : ℝ),
      1 ≤ L → 0 < ε → ε ≤ 1 → 0 ≤ γ → γ ≤ 1 →
      log (4*C/ε)/c ≤ ↑(L*L)*γ →
      let M := ⌈1/ε⌉₊
      let n := L*L
      let w := rows L K M
      (∀ (U : Gates σ L d) (o : Service σ L d), o.Entries U T j →
        ∀ (S : Finset (Site L)) (s : KeptTape S M),
          (keep o K M S s).2 ≤ B*(n+1)^q*2^(24*d*(w+d))) ∧
      ∀ (U : Gates σ L d) (o : Service σ L d), o.Model U γ T j →
        ∀ s : Tape L M, (run o K M none s).2 ≤ B*(n+1)^q*2^(24*d*(w+d)) ∧
          ∀ u ≤ L, (run o 0 M (some u) s).2 ≤ B*(n+1)^q*2^(24*d*(u+d)) := by
  obtain ⟨B,q,h⟩ := RouteCostModel.service_budget hC hc hd K T j
  refine ⟨3*B,q,?_⟩
  intro σ L γ ε hL he he' hg hg' hr M n w
  obtain ⟨_,_,_,_,_,hkeep,hfull⟩ := h σ L γ ε hL he he' hg hg' hr
  constructor
  · intro U o ho S s
    exact scale (keep_simulates o K M S s) ((hkeep U o ho).2.2 S s)
  · intro U o ho s
    have htime := (hfull U o ho).2.2 s
    exact ⟨scale (run_simulates o K M s) htime.1,
      fun u hu => scale (supplied_simulates o u M s) (htime.2 u hu)⟩

end Paper.OperationalCost
