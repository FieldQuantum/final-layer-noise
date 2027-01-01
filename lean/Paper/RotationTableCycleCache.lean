import Paper.EffectTable
import Paper.CyclePrecision

/-!
# Rotation tables for arbitrary cyclic matching orders

The single-site cache is independent of the schedule. The matrix cache
enumerates the actual list of physical edges, so a rotation on each wire
is absorbed into the last occurrence selected by that list.
-/

set_option autoImplicit false
namespace Paper.CycleEffectTable
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.HaarMeasure
open Paper.EffectPrecision (Code)
open Paper.CycleCircuit Paper.CyclePrecision
open Paper.DepthGeometry (Cyclic)
open Paper.RotationTable (SingleCode SingleClose)

variable {σ : ℕ → Fin 4} {L d r : ℕ}

/-- The ideal integer value, prior to replacing the last-gate tests
and entry arithmetic by bit algorithms. -/
def prepare (r : ℕ)
    (htouch : ∀ v, (touchingIndices (edges σ L d) v).Nonempty)
    (w : Site L → SingleCode) (z : Input σ L d) : Input σ L d :=
  RotationTable.layoutCode r (edges σ L d) htouch w z

theorem answers (htouch : ∀ v, (touchingIndices (edges σ L d) v).Nonempty)
    {U : Gates σ L d} {z : Input σ L d} {W : Site L → Gate Qubit}
    {w : Site L → SingleCode} (hz : Answers U (r+10) z)
    (hw : ∀ i, SingleClose (r+10) (W i) (w i)) :
    Answers (fun k => absorbFactor (edges σ L d) htouch W k * U k) r
      (prepare r htouch w z) := by
  rw [prepare, ← RotationTable.bitTable_eq htouch hz hw]
  exact RotationTable.bitTable_close htouch hz hw

abbrev MatrixCache (σ : ℕ → Fin 4) (L d : ℕ) := _root_.Vector
  (_root_.Vector (_root_.Vector (IntegerQuery.Pair × ℕ) 4) 4) (edges σ L d).length

/-- Sixteen charged integer evaluations for every occurrence, in order. -/
def matrices (r : ℕ) (w : Site L → SingleCode) (z : Input σ L d) : MatrixCache σ L d :=
  _root_.Vector.ofFn fun k => _root_.Vector.ofFn fun a : Fin 4 =>
    _root_.Vector.ofFn fun c : Fin 4 =>
      RotationTable.evaluate r (edges σ L d) w z k
        (finProdFinEquiv.symm a) (finProdFinEquiv.symm c)

def entry (v : MatrixCache σ L d) (k : Fin (edges σ L d).length) (a c : EdgeSpace) :
    IntegerQuery.Pair × ℕ :=
  v[k.val][(finProdFinEquiv a).val][(finProdFinEquiv c).val]

def gateInput (v : MatrixCache σ L d) : Input σ L d :=
  fun k a c => (entry v k a c).1

def gateCharge (v : MatrixCache σ L d) : ℕ :=
  ∑ k, ∑ a, ∑ c, (entry v k a c).2

theorem matrices_eq (r : ℕ) (w : Site L → SingleCode) (z : Input σ L d) :
    gateInput (matrices r w z) = RotationTable.bitTable r (edges σ L d) w z ∧
    gateCharge (matrices r w z) = RotationTable.bitCost r (edges σ L d) w z := by
  have he (k : Fin (edges σ L d).length) (a c : EdgeSpace) :
      entry (matrices r w z) k a c = RotationTable.evaluate r (edges σ L d) w z k a c := by
    simp [entry,matrices]
  constructor
  · funext k a c
    exact congrArg Prod.fst (he k a c)
  · simp only [gateCharge,he,RotationTable.bitCost]

theorem matrices_spec (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (H : Site L → Code)
    {U : Gates σ L d} {z : Input σ L d} (hz : Answers U (r+10) z) :
    let w := fun i => (H i).rotation (r+10)
    let v := matrices r w z
    gateInput v = prepare r (edges_touching_nonempty hσ hL hd) w z ∧
    gateCharge v ≤ RotationTable.bitBudget r L (d*(L*L)) := by
  intro w v
  have ht := edges_touching_nonempty hσ hL hd
  have hw (i : Site L) := (H i).rotation_close (r+10)
  change gateInput (matrices r w z) = _ ∧ gateCharge (matrices r w z) ≤ _
  rw [(matrices_eq r w z).1,(matrices_eq r w z).2]
  exact ⟨RotationTable.bitTable_eq ht hz hw,RotationTable.bitCost_le ht hz hw (gate_count σ L d)⟩

end Paper.CycleEffectTable
