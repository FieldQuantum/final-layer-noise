import Paper.OperationalCostEvent
import Paper.CycleColumnsBinary
import Paper.TensorCostCertificate

/-!
# Using the direct transfer in the row sampler

The sweep passes a concrete stored record to the next site. The same
lookup and write operations as in the binary sampler are used, including
the skipped-site branch. The comparison holds pointwise before imposing
precision or positivity conditions on any entry.
-/

set_option autoImplicit false
namespace Paper.OperationalCost
open Finset Paper.Circuit Paper.ReadoutSeeds Paper.TensorCost
open Paper.OracleInput (Record lookup write rowCost maskCost)

variable {L W w b d r : ℕ}

def row (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w : ℕ) (s : ↥T → Fin (2^b))
    (k : Fin (L*L)) (v : Record L × ℕ) : Record L × ℕ :=
  let i := Sampler.rowMajor L k
  let y := if hi : i ∈ T then target W ls T w i (lookup v.1) (s ⟨i,hi⟩)
    else (false, opCost W)
  (write v.1 k.val y.1, v.2 + (y.2 + rowCost L*opCost W))

def visit (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w : ℕ) (s : ↥T → Fin (2^b)) :
    (remaining cursor : ℕ) → cursor + remaining ≤ L*L → Record L × ℕ → Record L × ℕ
  | 0, _, _, v => v
  | k+1, j, h, v =>
    visit W ls T w s k (j+1) (by omega) (row W ls T w s ⟨j,by omega⟩ v)

def sweep (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w : ℕ) (s : ↥T → Fin (2^b)) :=
  visit W ls T w s (L*L) 0 (by omega) (Vector.ofFn fun _ => false, rowCost L*opCost W)

private theorem row_price {a b c d : ℕ} (ha : a ≤ 3*b) (hc : c ≤ 3*d) (k : ℕ) :
    a + (c+k) ≤ 3*(b + (d+k)) := by omega

private theorem row_simulates (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w : ℕ)
    (s : ↥T → Fin (2^b)) (j : ℕ) (hj : j < L*L) (v : Record L × ℕ)
    (h : Simulates v (bitSweep W ls T w s j)) :
    Simulates (row W ls T w s ⟨j,hj⟩ v) (bitSweep W ls T w s (j+1)) := by
  let i := Sampler.rowMajor L ⟨j,hj⟩
  rw [bitSweep,dif_pos hj]
  by_cases hi : i ∈ T
  · have ht := target_simulates W ls T w i (lookup (bitSweep W ls T w s j).1) (s ⟨i,hi⟩)
    simp only [row,show Sampler.rowMajor L ⟨j,hj⟩ = i from rfl,dif_pos hi,h.1,Simulates]
    exact ⟨congrArg (write _ _) ht.1,row_price h.2 ht.2 _⟩
  · simp only [row,show Sampler.rowMajor L ⟨j,hj⟩ = i from rfl,dif_neg hi,h.1,Simulates]
    exact ⟨trivial,row_price h.2 (Nat.le_mul_of_pos_left _ (by decide)) _⟩

private theorem visit_simulates (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w : ℕ)
    (s : ↥T → Fin (2^b)) (k j : ℕ) (hj : j+k ≤ L*L) (v : Record L × ℕ)
    (h : Simulates v (bitSweep W ls T w s j)) :
    Simulates (visit W ls T w s k j hj v) (bitSweep W ls T w s (j+k)) := by
  induction k generalizing j v with
  | zero => exact h
  | succ k ih =>
    rw [visit,show j+(k+1) = j+1+k by omega]
    exact ih _ (by omega) _ (row_simulates W ls T w s j (by omega) v h)

theorem sweep_simulates (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w : ℕ)
    (s : ↥T → Fin (2^b)) :
    Simulates (sweep W ls T w s) (bitSweep W ls T w s (L*L)) := by
  have h := visit_simulates W ls T w s (L*L) 0 (by omega) (bitSweep W ls T w s 0)
    ⟨rfl,Nat.le_mul_of_pos_left _ (by decide)⟩
  simpa only [sweep,bitSweep,Nat.zero_add] using h

def retained (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w b : ℕ)
    (s : ↥T → Fin (2^b)) : (↥T → Bool) × ℕ :=
  let v := sweep W ls T w s
  (fun i => lookup v.1 i.val, v.2 + rowCost L*opCost W)

def machine (W : ℕ) (ls : Table L) (w g u : ℕ) (s : Seed L b) : (Site L → Bool) × ℕ :=
  let S := bitMask W g s.1
  let v := sweep W ls (univ \ S) w (fun i => s.2 i.val)
  (lookup (bitFinish W S u s.2 v.1), v.2 + maskCost L*opCost W)

private theorem add_price {a b : ℕ} (h : a ≤ 3*b) (c : ℕ) : a+c ≤ 3*(b+c) := by omega

theorem retained_simulates (W : ℕ) (ls : Table L) (T : Finset (Site L)) (w b : ℕ)
    (s : ↥T → Fin (2^b)) :
    Simulates (retained W ls T w b s) (bitRetain W ls T w b s) := by
  have h := sweep_simulates W ls T w s
  simp only [Simulates,retained,bitRetain,h.1,true_and]
  exact add_price h.2 _

theorem machine_simulates (W : ℕ) (ls : Table L) (w g u : ℕ) (s : Seed L b) :
    Simulates (machine W ls w g u s) (bitMachine W ls w g u s) := by
  have h := sweep_simulates W ls (univ \ bitMask W g s.1) w (fun i => s.2 i.val)
  simp only [Simulates,machine,bitMachine,h.1,true_and]
  exact add_price h.2 _

/-- The original scratch-width allowance absorbs even the additional
factor of three on the narrower binary evaluator. -/
theorem op_margin (L d r b : ℕ) :
    3*opCost (digitsIn L d r b) ≤ opCost (width L d r b) := by
  have hw := digits_margin L d r b
  have hh := Nat.pow_le_pow_left
    (show 2*(digitsIn L d r b+1) ≤ width L d r b+1 by omega) 2
  unfold opCost
  nlinarith only [hh]

theorem Simulates.refines {α : Type} {p q t : α × ℕ}
    (h : Simulates p q) (hs : Refines (digitsIn L d r b) q t) :
    Refines (width L d r b) p t := by
  refine ⟨h.1.trans hs.1,(h.2.trans (Nat.mul_le_mul_left 3 hs.2)).trans ?_⟩
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (op_margin _ _ _ _)

theorem machine_refines {ls : Table L} (h : TableBounds ls d r)
    (hw : w ≤ L) {g u : ℕ} (hg : g ≤ 2^b) (hu : u ≤ 2^b) (s : Seed L b) :
    Refines (width L d r b) (machine (digitsIn L d r b) ls w g u s)
      (OracleInput.machine ls w g u s) :=
  (machine_simulates _ _ _ _ _ _).refines (bitMachine_refines h hw hg hu s)

theorem retained_refines {ls : Table L} (h : TableBounds ls d r)
    (T : Finset (Site L)) (hw : w ≤ L) (s : ↥T → Fin (2^b)) :
    Refines (width L d r b) (retained (digitsIn L d r b) ls T w b s)
      (OracleInput.retain ls T w b s) :=
  (retained_simulates _ _ _ _ _ _).refines (bitRetain_refines h T hw s)

end Paper.OperationalCost
