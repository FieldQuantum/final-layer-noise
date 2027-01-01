import Paper.OracleInputLaw
import Paper.OracleInputSelect
import Paper.TensorChainOracle
import Paper.TensorCostBudget
import Paper.TensorCostToss

/-! Counted sampling by two tensor-chain contractions per retained site. -/

set_option autoImplicit false
namespace Paper.OracleInput
open Finset FinalLayer
open Paper.Circuit Paper.LightCone Paper.Strip Paper.GatePrecision
open Paper.Sampler Paper.FinitePrecision Paper.IntegerQuery Paper.ReadoutSeeds
open Paper.TensorCost

variable {L d r : ℕ}

variable {b : ℕ} {ls : Table L} {U : Gates L d}

/-- One query selects only once, runs the two signed event contractions
and performs the integer comparison. The query reads a stored prefix. -/
def target (ls : Table L) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (word : Fin (2^b)) : Bool × ℕ :=
  let p := prepare ls T w i
  let e := TensorChain.selectedEvent p.1.2 p.1.1 w i x
  let z := e false
  let o := e true
  (toss b z.1 o.1 word, p.2 + (z.2 + o.2) + tossCost)

theorem target_spec (ls : Table L) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (word : Fin (2^b)) :
    let e := TensorChain.event ls T w i x
    target ls T w i x word =
      (toss b (e false).1 (e true).1 word,
        (prepare ls T w i).2 + ((e false).2 + (e true).2) + tossCost) := by
  simp only [target, prepare_eq, TensorChain.event]

theorem target_eq (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (word : Fin (2^b)) :
    (target ls T w i x word).1 =
      draw (queries ls (context T w i) i) (context T w i) i x b word := by
  rw [target_spec]
  simp only [toss_eq]
  exact (TensorChain.event_draw h T w i x b word).1

def eventBudget (L d w : ℕ) := TensorChain.queryBudget (stripDim L d w) L d

def targetBudget (L d w : ℕ) := selectionBudget L d + 2 * eventBudget L d w + tossCost

theorem target_cost (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L)
    (x : Site L → Bool) (word : Fin (2^b)) :
    (target ls T w i x word).2 ≤ targetBudget L d w := by
  rw [target_spec]
  exact Nat.add_le_add_right (Nat.add_le_add (prepare_cost h T w i)
    ((TensorChain.event_draw h T w i x b word).2.trans
      (Nat.mul_le_mul_left 2 (TensorChain.queryBudget_mono (dim_le_stripDim _ _ _) _ _)))) _

/-- Row-major memory for the prefix. Every lookup reads a stored bit. -/
abbrev Record (L : ℕ) := _root_.Vector Bool (L*L)

def lookup (v : Record L) (i : Site L) : Bool := v[((rowMajor L).symm i).val]

def write (v : Record L) (k : ℕ) (a : Bool) : Record L :=
  _root_.Vector.ofFn fun j => if j.val = k then a else v[j.val]

theorem lookup_write (v : Record L) (k : ℕ) (a : Bool) (i : Site L) :
    lookup (write v k a) i = if rank i = k then a else lookup v i := by
  simp only [lookup, write, Vector.getElem_ofFn]
  rfl

/-- Allocation, copying all n bits, row-major address conversion, membership
scan over T, seed lookup, and iteration. This allowance also initializes
an empty prefix. -/
def rowCost (L : ℕ) := 64*(L*L+1)

def sweepBits (ls : Table L) (T : Finset (Site L)) (w : ℕ) (seed : ↥T → Fin (2^b)) :
    ℕ → Record L × ℕ
  | 0 => (_root_.Vector.ofFn (fun _ => false), rowCost L)
  | k+1 =>
    let v := sweepBits ls T w seed k
    if hk : k < L*L then
      let i := rowMajor L ⟨k,hk⟩
      let choice := if hi : i ∈ T then target ls T w i (lookup v.1) (seed ⟨i,hi⟩) else (false, 1)
      (write v.1 k choice.1, v.2 + (choice.2 + rowCost L))
    else v

private theorem rank_eq {k : ℕ} (hk : k < L*L) {i : Site L} (hi : rank i = k) :
    rowMajor L ⟨k,hk⟩ = i :=
  ((Equiv.symm_apply_eq (rowMajor L)).mp (show (rowMajor L).symm i = ⟨k,hk⟩ from Fin.ext hi)).symm

/-- The materialized prefix has precisely the value of the recursive sweep.
In particular the expensive contractions are never invoked to read a bit. -/
theorem sweepBits_eq (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (seed : ↥T → Fin (2^b)) {k : ℕ} (hk : k ≤ L*L) :
    lookup (sweepBits ls T w seed k).1 =
      sweep T (context T w) (fun i => queries ls (context T w i) i) seed k := by
  induction k with
  | zero =>
    funext i
    simp [sweepBits, sweep, lookup]
  | succ k ih =>
    have hk' : k < L*L := hk
    have prev := ih hk'.le
    funext i
    rw [sweepBits, dif_pos hk', sweep]
    simp only [lookup_write]
    by_cases hi : rank i = k
    · rw [if_pos hi, if_pos hi, rank_eq hk' hi]
      by_cases ht : i ∈ T
      · rw [dif_pos ht, dif_pos ht]
        simp only [target_eq h, prev]
      · simp only [dif_neg ht]
    · simp only [if_neg hi, prev]

def sweepBudget (L d w k : ℕ) := rowCost L + k*(targetBudget L d w + rowCost L)

theorem sweepBits_cost (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ)
    (seed : ↥T → Fin (2^b)) {k : ℕ} (hk : k ≤ L*L) :
    (sweepBits ls T w seed k).2 ≤ sweepBudget L d w k := by
  induction k with
  | zero => simp [sweepBits, sweepBudget]
  | succ k ih =>
    have hk' : k < L*L := hk
    rw [sweepBits, dif_pos hk', sweepBudget, Nat.succ_mul, ← Nat.add_assoc]
    dsimp only
    refine Nat.add_le_add (ih hk'.le) (Nat.add_le_add_right ?_ _)
    split
    · exact target_cost h _ _ _ _ _
    · unfold targetBudget tossCost
      omega

/-- Retained-only output, for a supplied fixed mask or other local labels. -/
def retain (ls : Table L) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2^b)) : (↥T → Bool) × ℕ :=
  let v := sweepBits ls T w seed (L*L)
  (fun i => lookup v.1 i.val, v.2 + rowCost L)

theorem retain_eq (h : Accurate U r ls) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2^b)) :
    (retain ls T w b seed).1 = output ls T w b seed := by
  simp only [retain, sweepBits_eq h _ _ _ le_rfl, context_eq, output]

theorem retain_law (h : Accurate U r ls) (T : Finset (Site L)) (w b : ℕ) (z : ↥T → Bool) :
    ((univ.filter fun seed => (retain ls T w b seed).1 = z).card : ℝ) /
      Fintype.card (↥T → Fin (2^b)) = (rule ls b).law T w z := by
  simp only [retain_eq h, output_law]

/-- Fill each lost site independently, without reading a gate. -/
def finish (S : Finset (Site L)) (u : ℕ) (r : Words L b) (v : Record L) : Record L :=
  _root_.Vector.ofFn fun j =>
    let i := rowMajor L j
    if i ∈ S then decide (u ≤ (r i).val) else v[j.val]

theorem finish_eq (S : Finset (Site L)) (u : ℕ) (r : Words L b) (v : Record L)
    (i : Site L) :
    lookup (finish S u r v) i = if i ∈ S then decide (u ≤ (r i).val) else lookup v i := by
  simp [finish, lookup]

/-- Mask comparisons, set difference by scans, and a final full output pass. -/
def maskCost (L : ℕ) := 64*(L*L+1)^2

/-- The actual full-string integer sampler on a supplied circuit table.
The return value carries the operation counter separately from the bit vector. -/
def machine (ls : Table L) (w g u : ℕ) (seed : Seed L b) : (Site L → Bool) × ℕ :=
  let S := mask g seed.1
  let v := sweepBits ls (univ \ S) w (fun i => seed.2 i.val) (L*L)
  (lookup (finish S u seed.2 v.1), v.2 + maskCost L)

theorem machine_eq (h : Accurate U r ls) (w g u : ℕ) (seed : Seed L b) :
    (machine ls w g u seed).1 = simulate ls w g u seed := by
  funext i
  simp only [machine, finish_eq, sweepBits_eq h _ _ _ le_rfl, simulate, execute, complete]

theorem machine_law (h : Accurate U r ls) (w b g u : ℕ) (x : Site L → Bool) :
    ((univ.filter fun seed : Seed L b => (machine ls w g u seed).1 = x).card : ℝ) /
      Fintype.card (Seed L b) = law ls w b g u x := by
  simp only [machine_eq h, law]

/-- Build and cache the circuit table once at the start of a sample. -/
def fromInput (z : Input L d) (w g u : ℕ) (seed : Seed L b) : (Site L → Bool) × ℕ :=
  let p := stage z
  let y := machine p.1 w g u seed
  (y.1, p.2 + y.2)

theorem fromInput_eq {z : Input L d} (h : Answers U r z) (w g u : ℕ) (seed : Seed L b) :
    (fromInput z w g u seed).1 = simulate (build z) w g u seed := by
  simp only [fromInput, stage_eq, machine_eq (build_accurate h)]

/-- One conservative budget shared by retained-only, full-string, and
table-loading entry points. Every possible site may be retained. -/
def outerCost (L d D : ℕ) :=
  stageBudget L d + rowCost L +
    (L*L)*(selectionBudget L d + 2 * TensorChain.queryBudget D L d + tossCost + rowCost L) +
    maskCost L

private theorem scalar_cost (n D : ℕ) :
    stageBudget (n+1) (n+1) + rowCost (n+1) +
      ((n+1)*(n+1))*(selectionBudget (n+1) (n+1) + 2 * (4096*(n+1)^8*(D+1)^2) +
        tossCost + rowCost (n+1)) + maskCost (n+1) ≤ 65536*(n+1)^14*(D+1)^2 := by
  unfold stageBudget rowCost selectionBudget tossCost maskCost
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem outerCost_le (L d w : ℕ) :
    outerCost L d (stripDim L d w) ≤ wordBudget L d w := by
  let D := stripDim L d w
  have hL : L ≤ L+d+1 := by omega
  have hd : d ≤ L+d+1 := by omega
  apply le_trans _ (scalar_cost (L+d) D)
  unfold outerCost stageBudget rowCost selectionBudget TensorChain.queryBudget maskCost
  gcongr

theorem budget_le (L d w : ℕ) :
    stageBudget L d + (sweepBudget L d w (L*L) + maskCost L) ≤ wordBudget L d w := by
  apply le_trans _ (outerCost_le L d w)
  unfold outerCost sweepBudget targetBudget eventBudget
  rw [← Nat.add_assoc, ← Nat.add_assoc]

theorem retain_cost (h : Accurate U r ls) (T : Finset (Site L)) (w b : ℕ)
    (seed : ↥T → Fin (2^b)) : (retain ls T w b seed).2 ≤ wordBudget L d w := by
  apply le_trans _ (budget_le _ _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.add_le_add (sweepBits_cost h _ _ _ le_rfl) (Nat.mul_le_mul_left 64
    (Nat.le_self_pow (by decide) _))

theorem machine_cost (h : Accurate U r ls) (w g u : ℕ) (seed : Seed L b) :
    (machine ls w g u seed).2 ≤ wordBudget L d w := by
  apply le_trans _ (budget_le _ _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.add_le_add_right (sweepBits_cost h _ _ _ le_rfl) _

theorem fromInput_cost {z : Input L d} (h : Answers U r z) (w g u : ℕ) (seed : Seed L b) :
    (fromInput z w g u seed).2 ≤ wordBudget L d w := by
  apply le_trans _ (budget_le _ _ _)
  exact Nat.add_le_add (stage_cost z) (Nat.add_le_add_right
    (sweepBits_cost (stage_accurate h) _ _ _ le_rfl) _)

end Paper.OracleInput
