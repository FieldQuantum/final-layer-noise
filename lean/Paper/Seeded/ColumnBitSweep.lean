import Paper.Seeded.ColumnSample
import Paper.Seeded.ColumnArithmetic
import Paper.Seeded.ColumnBudget

/-!
# Composing a bit-level transition with the complete seeded sampler

For each retained site the bit kernel receives exactly the gate list
selected by the mask and window. Its result and work may depend on the
entire previous record and its own random word. Equality and the work
bound below hold for every fixed seed array, before taking averages.
Indexing, row control, masking and filling keep their fixed word
allowances at the same bit price as the transition.
-/

set_option autoImplicit false
namespace Paper.Seeded.ColumnBitSweep

open Finset Paper.Seeded.Circuit Paper.Seeded.Sampler Paper.Seeded.IntegerQuery Paper.Seeded.ColumnPack
open Paper.Seeded.ColumnInput Paper.Seeded.ColumnLocal Paper.Seeded.ColumnReadout Paper.Seeded.ColumnNoise
open Paper.Seeded.ColumnSample Paper.Seeded.ColumnArithmetic

abbrev Kernel (L b : ℕ) := List (WordGate L) → Finset (Site L) → Site L →
  (Site L → Bool) → Fin (2^b) → BinaryCost.Run Bool

variable {L d w p b k : ℕ} {F : Kernel L b} {G : Layers L} {T : Finset (Site L)}

/-- The transition refines the charged word algorithm on every admissible
cone. No hypothesis on the probability of the supplied record is needed. -/
def Refines (F : Kernel L b) (d w p k : ℕ) : Prop :=
  ∀ (gs : List (WordGate L)), Fits gs (ColumnSchedule.slots d w) → Small gs p →
    gs.length ≤ d*(L*L) → ∀ A i x seed,
      let a := F gs A i x seed
      let r := ColumnSchedule.draw d (ColumnSchedule.slots d w) gs A i x seed
      a.val = r.val ∧ a.ops ≤ r.ops * bitUnits k

abbrev Record (L : ℕ) := BinaryCost.Run (Site L → Bool)

def step (F : Kernel L b) (k w : ℕ) (G : Layers L) (T : Finset (Site L))
    (seed : ↥T → Fin (2^b)) (r : Record L) (j : Fin (L*L)) : Record L :=
  let i := rowMajor L j
  let ops := r.ops + (L*L+8) * bitUnits k
  if h : i ∈ T then
    let A := retainedWindow T w i
    let a := F (cone G A i) A i r.val (seed ⟨i,h⟩)
    ⟨Function.update r.val i a.val, ops + a.ops⟩
  else ⟨Function.update r.val i false, ops⟩

def visit (F : Kernel L b) (k w : ℕ) (G : Layers L) (T : Finset (Site L))
    (seed : ↥T → Fin (2^b)) : ℕ → Record L
  | 0 => ⟨fun _ => false, 0⟩
  | j+1 =>
    let t := visit F k w G T seed j
    if h : j < L*L then step F k w G T seed t ⟨j,h⟩ else t

/-- The three arrays choose a mask, drive the sweep, and fill the erased sites. -/
def run (F : Kernel L b) (k d w : ℕ) (G : Layers L) (z : ℤ) (a : Seeds L b) : Record L :=
  let S := mask (clip b z) a.1
  let T := univ \ S
  let t := visit F k w G T (fun i => a.2.1 i.val) (L*L)
  let y := complete (2^(b-1)) S (fun i => t.val i.val) a.2.2
  ⟨y, overhead L d b * bitUnits k + t.ops⟩

theorem step_spec (hG : ColumnSweep.Valid G d w p) (hF : Refines F d w p k)
    (seed : ↥T → Fin (2^b)) (j : Fin (L*L)) (r : Record L) (t : ColumnSweep.Trace L)
    (hv : r.val = t.val) (hc : r.ops ≤ t.ops * bitUnits k) :
    let a := step F k w G T seed r j
    let z := ColumnSweep.step G d w T seed t j
    a.val = z.val ∧ a.ops ≤ z.ops * bitUnits k := by
  have base : r.ops + (L*L+8) * bitUnits k ≤ (t.ops + (L*L+8)) * bitUnits k := by
    rw [Nat.add_mul t.ops]
    exact Nat.add_le_add_right hc _
  simp only [step, ColumnSweep.step, hv]
  split
  · rename_i h
    obtain ⟨hfit,hsmall,hlen⟩ := hG.2.2 T (rowMajor L j)
    have hh := hF _ hfit hsmall hlen (retainedWindow T w (rowMajor L j)) (rowMajor L j)
      t.val (seed ⟨_,h⟩)
    dsimp only
    rw [hh.1, Nat.add_mul (t.ops + (L*L+8))]
    exact ⟨rfl,Nat.add_le_add base hh.2⟩
  · exact ⟨rfl,base⟩

theorem visit_spec (hG : ColumnSweep.Valid G d w p) (hF : Refines F d w p k)
    (seed : ↥T → Fin (2^b)) (j : ℕ) :
    let a := visit F k w G T seed j
    let t := ColumnSweep.visit G d w T seed j
    a.val = t.val ∧ a.ops ≤ t.ops * bitUnits k := by
  induction j with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ j ih =>
    simp only [visit, ColumnSweep.visit]
    split
    · exact step_spec hG hF seed _ _ _ ih.1 ih.2
    · exact ih

theorem run_spec (hG : ColumnSweep.Valid G d w p) (hF : Refines F d w p k)
    (z : ℤ) (a : Seeds L b) :
    let r := run F k d w G z a
    r.val = (simulate G d w z a).val ∧ r.ops ≤ (simulate G d w z a).ops * bitUnits k := by
  let T := univ \ mask (clip b z) a.1
  have hv := visit_spec hG hF (T := T) (fun i => a.2.1 i.val) (L*L)
  simp only [run, simulate, Nat.add_mul]
  exact ⟨by rw [hv.1], Nat.add_le_add_left hv.2 _⟩

end Paper.Seeded.ColumnBitSweep
