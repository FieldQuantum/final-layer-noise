import Paper.CyclePrecision
import Paper.OracleInputMachine
import Paper.TensorChainRefine

/-!
# The counted sampler for an arbitrary matching schedule

Only the table assembly depends on the schedule. The selected-cone
contraction, two-outcome normalization, prefix vector and mask sampler
are the same executable functions for every sequence of the four
matchings. All equalities below hold for each seed before averaging.
-/

set_option autoImplicit false
namespace Paper.CycleColumns
open Finset FinalLayer Paper.Circuit Paper.ReadoutSeeds
open Paper.IntegerQuery (draw numerator sweep rank)
open Paper.Sampler Paper.TensorCost Paper.CycleCircuit Paper.CyclePrecision
open Paper.OracleInput (cone cone_flatten target target_spec targetBudget prepare
  sweepBits lookup lookup_write sweepBudget rowCost machine finish_eq retain
  budget_le stageBudget maskCost rule output output_law law)

variable {σ : ℕ → Fin 4} {L d r b : ℕ}
variable {U : Gates σ L d} {ls : Table L}

theorem event_eq (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (TensorChain.event ls T w i x s).1 =
      numerator (queries ls (context T w i) i) (context T w i) i x s := by
  rw [TensorChain.event_def, context_eq, ← cone_flatten]
  apply TensorChain.selectedEvent_eq _ _ _ _ _ _ (cone_matching h _ _) (cone_adj h _ _)
  intro g hg
  obtain ⟨h₁, h₂⟩ := cone_inside h T w i g hg
  rw [cone_length h]
  exact ⟨TensorChain.inside_of_ball h₁, TensorChain.inside_of_ball h₂⟩

theorem event_cost (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (s : Bool) :
    (TensorChain.event ls T w i x s).2 ≤ TensorChain.queryBudget (TensorChain.dim w d i) L d := by
  rw [TensorChain.event_def, TensorChain.selectedEvent_cost, cone_length h]
  exact TensorChain.wordCharge_le (cone_count h _ _) _

theorem target_eq (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (seed : Fin (2^b)) :
    (target ls T w i x seed).1 =
      draw (queries ls (context T w i) i) (context T w i) i x b seed := by
  simp only [target_spec, toss_eq, event_eq h, draw]

theorem target_cost (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (seed : Fin (2^b)) :
    (target ls T w i x seed).2 ≤ targetBudget L d w := by
  have he (s : Bool) := (event_cost h T w i x s).trans
    (TensorChain.queryBudget_mono (dim_le_stripDim w d i) L d)
  rw [target_spec, targetBudget, two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add (prepare_cost h T w i)
    (Nat.add_le_add (he false) (he true))) _

/-- Simultaneous invariant for the materialized prefix and the operation count. -/
theorem sweep_spec (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (seed : ↥T → Fin (2^b)) {k : ℕ} (hk : k ≤ L*L) :
    let z := sweepBits ls T w seed k
    lookup z.1 = sweep T (context T w) (fun i => queries ls (context T w i) i) seed k ∧
    z.2 ≤ sweepBudget L d w k := by
  induction k with
  | zero =>
    simp only [sweepBits, sweepBudget, zero_mul, add_zero, le_refl, and_true]
    funext v
    simp [lookup, sweep]
  | succ k ih =>
    have hk' : k < L*L := hk
    obtain ⟨hv, hc⟩ := ih hk'.le
    rw [sweepBits, dif_pos hk']
    constructor
    · funext v
      simp only [lookup_write, sweep, hv]
      by_cases hr : rank v = k
      · have he : rowMajor L ⟨k,hk'⟩ = v :=
          (Equiv.symm_apply_eq (rowMajor L)).mp
            (show (rowMajor L).symm v = ⟨k,hk'⟩ from Fin.ext hr) |>.symm
        simp only [hr, ↓reduceIte, he]
        by_cases ht : v ∈ T
        · simp only [dif_pos ht, target_eq h]
        · simp only [dif_neg ht]
      · simp only [if_neg hr]
    · rw [sweepBudget, Nat.succ_mul, ← Nat.add_assoc]
      refine Nat.add_le_add hc (Nat.add_le_add_right ?_ _)
      split
      · exact target_cost h _ _ _ _ _
      · unfold targetBudget tossCost
        omega

theorem retain_eq (h : Accurate U r ls) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2^b)) :
    (retain ls T w b seed).1 = output ls T w b seed := by
  simp only [retain, (sweep_spec h T w seed le_rfl).1, context_eq, output]

theorem retain_law (h : Accurate U r ls) (T : Finset (Site L)) (w b : ℕ) (z : ↥T → Bool) :
    ((univ.filter fun seed => (retain ls T w b seed).1 = z).card : ℝ) /
      Fintype.card (↥T → Fin (2^b)) = (rule ls b).law T w z := by
  simp only [retain_eq h, output_law]

theorem retain_cost (h : Accurate U r ls) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2^b)) :
    (retain ls T w b seed).2 ≤ wordBudget L d w := by
  apply le_trans _ (budget_le _ _ _)
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.add_le_add (sweep_spec h T w seed le_rfl).2 (Nat.mul_le_mul_left 64
    (Nat.le_self_pow (by decide) _))

theorem machine_eq (h : Accurate U r ls) (w g u : ℕ) (seed : Seed L b) :
    (machine ls w g u seed).1 = simulate ls w g u seed := by
  funext i
  simp only [machine, finish_eq, (sweep_spec h _ _ _ le_rfl).1, simulate, execute, complete]

theorem machine_cost (h : Accurate U r ls) (w g u : ℕ) (seed : Seed L b) :
    (machine ls w g u seed).2 ≤ wordBudget L d w := by
  apply le_trans _ (budget_le _ _ _)
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.add_le_add_right (sweep_spec h _ _ _ le_rfl).2 _

theorem machine_law (h : Accurate U r ls) (w b g u : ℕ) (x : Site L → Bool) :
    ((univ.filter fun seed : Seed L b => (machine ls w g u seed).1 = x).card : ℝ) /
      Fintype.card (Seed L b) = OracleInput.law ls w b g u x := by
  simp only [machine_eq h, OracleInput.law]

/-- The only schedule-dependent part of the machine is the initial table. -/
def fromInput (z : Input σ L d) (w g u : ℕ) (seed : Seed L b) : (Site L → Bool) × ℕ :=
  let p := stage z
  let y := machine p.1 w g u seed
  (y.1, p.2 + y.2)

variable {z : Input σ L d}

theorem fromInput_eq (h : Answers U r z) (w g u : ℕ) (seed : Seed L b) :
    (fromInput z w g u seed).1 = simulate (build z) w g u seed := by
  simp only [fromInput, stage_eq, machine_eq (build_accurate h)]

theorem fromInput_law (h : Answers U r z) (w b g u : ℕ) (x : Site L → Bool) :
    ((univ.filter fun seed : Seed L b => (fromInput z w g u seed).1 = x).card : ℝ) /
      Fintype.card (Seed L b) = OracleInput.law (build z) w b g u x := by
  simp only [fromInput_eq h, OracleInput.law]

theorem fromInput_cost (h : Answers U r z) (w g u : ℕ) (seed : Seed L b) :
    (fromInput z w g u seed).2 ≤ wordBudget L d w := by
  apply le_trans _ (budget_le _ _ _)
  exact Nat.add_le_add (stage_cost z) (Nat.add_le_add_right
    (sweep_spec (stage_accurate h) _ _ _ le_rfl).2 _)

end Paper.CycleColumns
