import Paper.Seeded.ColumnBitDraw
import Paper.Seeded.ColumnBitSweep
import Paper.Seeded.ColumnOracle
import Paper.Seeded.ColumnParameters
import Paper.Seeded.ColumnAccuracy

/-!
# The bit-priced sampler for finite gate and rate data

The public integer m requests error 2^(-m). The code uses Nat.log2 on
the integer n and a fixed integer t determined by the depth. The 16 pairs
of signed coefficients are converted once per gate occurrence. A shift
rounds toward negative infinity, including for negative odd inputs.
-/
set_option autoImplicit false
namespace Paper.Seeded.ColumnProgram
open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.GatePrecision Paper.Seeded.FinitePrecision
open Paper.Seeded.ColumnInput Paper.Seeded.ColumnSample Paper.Seeded.ColumnSchedule Paper.Seeded.ColumnPrecision
open Paper.Seeded.ColumnOracle Paper.Seeded.ColumnReadout Paper.Seeded.ColumnParameters
open Paper.Seeded.ColumnBudget (registers prepare)
open Paper.Seeded.ColumnArithmetic (bitUnits)

variable {L d w b p : ℕ} {E : Encoder} {γ : ℝ} {y : ℤ}

def shiftValue (k : ℕ) (z : ℤ) : ℤ :=
  (shift k (BinaryCost.reprInt z)).val.denote

def tableIndex : EdgeSpace × EdgeSpace ≃ Fin 16 :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

def loadCode (p : ℕ) (c : Code) : Code :=
  let entries := List.ofFn fun j : Fin 16 =>
    let u := tableIndex.symm j
    let z := c u.1 u.2
    (shiftValue (p+2) z.1, shiftValue (p+2) z.2)
  fun a b => entries.get ⟨(tableIndex (a,b)).val, by
    simp only [entries, List.length_ofFn]
    exact (tableIndex (a,b)).isLt⟩

def loadLayers (p : ℕ) (G : Layers L) : Layers L :=
  G.map (List.map fun g => (g.1, g.2.1, loadCode p g.2.2))

theorem loadCode_eq (hE : Accurate p E) (G : Gate EdgeSpace) :
    loadCode p (E G) = convertCode (E G) := by
  funext a b
  have ha := max_lt_iff.mp (gate_bits hE G a b)
  simp only [loadCode, List.get_eq_getElem, List.getElem_ofFn, Fin.eta,
    Equiv.symm_apply_apply, shiftValue, convertCode]
  exact Prod.ext (round_cost (k := p+2) ha.1).1 (round_cost (k := p+2) ha.2).1

theorem load_eq (hE : Accurate p E) (U : Gates L d) :
    loadLayers p (coded E U) = coded (convert E) U := by
  simp only [loadLayers, coded, List.map_map, Function.comp_def, ColumnPrecision.word, loadCode_eq hE]
  rfl

/-- Core operating on the requested integer lengths and finite data.
The cost of fetching input from the oracle is accounted for separately. -/
def execute (G : Layers L) (d w : ℕ) (y : ℤ) (a : Seeds L b) : ColumnBitSweep.Record L :=
  let k := registers L d w b
  let p := ColumnBudget.precision L d b
  let F := ColumnBitDraw.draw (L := L) (b := b) k d (slots d w)
  let x := ColumnBitSweep.run F k d w (loadLayers p G) (shiftValue (b+1) y) a
  ⟨x.val, prepare L d b + x.ops⟩

theorem refined (d w : ℕ) :
    let k := registers L d w b
    let p := ColumnBudget.precision L d b
    ColumnBitSweep.Refines (ColumnBitDraw.draw (L := L) (b := b) k d (slots d w))
      d w (p+2) k := by
  intro k p gs h hg _ A i x seed
  exact ColumnBitDraw.draw_spec h hg (ColumnBitDraw.room L d w b) A i x seed

theorem execute_spec (hE : Accurate (ColumnBudget.precision L d b) E)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hy : |(y:ℝ)/2^(b+1)-γ| ≤ 1/2^(b+1))
    (U : Gates L d) (w : ℕ) (a : Seeds L b) :
    let r := execute (coded E U) d w y a
    r.val = (simulate (coded (convert E) U) d w (ColumnOracle.round y) a).val ∧
    r.ops ≤ prepare L d b + ColumnSample.wordBound L d w b * bitUnits (registers L d w b) := by
  have hG := valid (close hE) U w
  have hz : shiftValue (b+1) y = ColumnOracle.round y :=
    (round_cost (k := b+1) (noise_bits hg hg' hy)).1
  have hs := ColumnBitSweep.run_spec hG (refined (b := b) d w) (ColumnOracle.round y) a
  have hsize := ColumnNoise.clip_input_size hg hg' (round_error hy)
  have hw := resource hG (ColumnOracle.round y) hsize a
  simp only [execute, load_eq hE, hz]
  exact ⟨hs.1, Nat.add_le_add_left (hs.2.trans (Nat.mul_le_mul_right _ hw.1)) _⟩

/-- Word scans for parameter preparation. The public parameters are counted
even if the short-window branch is not taken. -/
def control (L d t b : ℕ) :=
  let k := L*L + d + t + b + 32
  (k+32) * bitUnits k

def sample (t d m : ℕ) (G : Layers L) (y : ℤ) (a : Seeds L (bitsInt L m)) :
    ColumnBitSweep.Record L :=
  let x := execute G d (windowInt t L m) y a
  ⟨x.val, control L d t (bitsInt L m) + x.ops⟩

/-- The output law is induced by the explicit seed program. -/
noncomputable def law (t d m : ℕ) (G : Layers L) (y : ℤ) :=
  prob (fun a : Seeds L (bitsInt L m) => (sample t d m G y a).val)

theorem law_eq (t m : ℕ) (hE : Accurate (ColumnBudget.precision L d (bitsInt L m)) E)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hy : |(y:ℝ)/2^(bitsInt L m+1)-γ| ≤ 1/2^(bitsInt L m+1)) (U : Gates L d) :
    law t d m (coded E U) y =
      distribution (coded (convert E) U) d (windowInt t L m) (bitsInt L m) (ColumnOracle.round y) :=
  congrArg prob (funext fun a => (execute_spec hE hg hg' hy U (windowInt t L m) a).1)

end Paper.Seeded.ColumnProgram
