import Paper.EffectMachine
import Paper.EffectWidth
import Paper.RotationTableBits
import Paper.OracleInputSelect

/-!
# Caching the preprocessed effects and rotated gates

Each qubit contributes one stored pair of eigenvalue numerators and one
rotation. The rotation entries are read when the corresponding endpoint
is visited, so no pivot is recomputed when processing a gate. Similarly,
each rotated gate entry is evaluated once and stored with its charge.
-/

set_option autoImplicit false
namespace Paper.EffectTable
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete Paper.HaarMeasure
open Paper.EffectPrecision (Code)
open Paper.FinitePrecision (Gates)
open Paper.GatePrecision (gate_count)
open Paper.RotationTable (SingleCode)
open Paper.OracleInput (Input Answers)

variable {L d b r : ℕ} {H : Site L → Code} {M : Site L → QubitChannel}

abbrev Cache (L : ℕ) :=
  _root_.Vector ((ℤ × ℤ × SingleCode) × ℕ) (L*L)

/-- The gate evaluator uses ten guard bits for both inputs. -/
def cache (b r : ℕ) (H : Site L → Code) : Cache L :=
  _root_.Vector.ofFn fun j => EffectMachine.machine b (r+10) (H (Sampler.rowMajor L j))

def lookup (v : Cache L) (i : Site L) : ℤ × ℤ × SingleCode :=
  v[((Sampler.rowMajor L).symm i).val].1

def charge (v : Cache L) : ℕ :=
  ∑ j : Fin (L*L), v[j.val].2

def upper (v : Cache L) (i : Site L) : ℤ := (lookup v i).1
def lower (v : Cache L) (i : Site L) : ℤ := (lookup v i).2.1
def rotation (v : Cache L) (i : Site L) : SingleCode := (lookup v i).2.2

theorem cache_spec (r : ℕ) (h : ∀ i, (H i).Valid (M i) b) :
    upper (cache b r H) = (fun i => (H i).high) ∧
    lower (cache b r H) = (fun i => (H i).low) ∧
    rotation (cache b r H) = (fun i => (H i).rotation (r+10)) ∧
    charge (cache b r H) ≤ L*L*(1048576*(b+(r+10)+20)^2) := by
  have hs (i : Site L) := EffectMachine.machine_spec (r+10)
    (h i).width.1 (h i).width.2.1 (h i).width.2.2.1 (h i).width.2.2.2
  have he (i : Site L) : lookup (cache b r H) i =
      ((H i).high,(H i).low,(H i).rotation (r+10)) := by
    simpa [cache,lookup] using (hs i).1
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    rw [upper,he]
  · funext i
    rw [lower,he]
  · funext i
    rw [rotation,he]
  · unfold charge
    refine (sum_le_sum (g := fun _ => 1048576*(b+(r+10)+20)^2) ?_).trans (by simp)
    intro j _
    simpa [cache] using (hs (Sampler.rowMajor L j)).2

abbrev MatrixCache (L d : ℕ) := _root_.Vector
  (_root_.Vector (_root_.Vector (IntegerQuery.Pair × ℕ) 4) 4) (circuitEdges L d).length

/-- Sixteen charged integer evaluations for every occurrence, in order. -/
def matrices (r : ℕ) (w : Site L → SingleCode) (z : Input L d) : MatrixCache L d :=
  _root_.Vector.ofFn fun k => _root_.Vector.ofFn fun a : Fin 4 =>
    _root_.Vector.ofFn fun c : Fin 4 =>
      RotationTable.evaluate r (circuitEdges L d) w z k
        (finProdFinEquiv.symm a) (finProdFinEquiv.symm c)

def entry (v : MatrixCache L d) (k : Fin (circuitEdges L d).length) (a c : EdgeSpace) :
    IntegerQuery.Pair × ℕ :=
  v[k.val][(finProdFinEquiv a).val][(finProdFinEquiv c).val]

def gateInput (v : MatrixCache L d) : Input L d :=
  fun k a c => (entry v k a c).1

def gateCharge (v : MatrixCache L d) : ℕ :=
  ∑ k, ∑ a, ∑ c, (entry v k a c).2

theorem matrices_eq (r : ℕ) (w : Site L → SingleCode) (z : Input L d) :
    gateInput (matrices r w z) = RotationTable.bitTable r (circuitEdges L d) w z ∧
    gateCharge (matrices r w z) = RotationTable.bitCost r (circuitEdges L d) w z := by
  have he (k : Fin (circuitEdges L d).length) (a c : EdgeSpace) :
      entry (matrices r w z) k a c = RotationTable.evaluate r (circuitEdges L d) w z k a c := by
    simp [entry,matrices]
  constructor
  · funext k a c
    exact congrArg Prod.fst (he k a c)
  · simp only [gateCharge,he,RotationTable.bitCost]

theorem matrices_spec (hL : 2 ≤ L) (hd : 2 ≤ d) (H : Site L → Code)
    {U : Gates L d} {z : Input L d} (hz : Answers U (r+10) z) :
    let w := fun i => (H i).rotation (r+10)
    let v := matrices r w z
    gateInput v = RotationTable.prepare r (circuitEdges_touching_nonempty hL hd) w z ∧
    gateCharge v ≤ RotationTable.bitBudget r L (d*(L*L)) := by
  intro w v
  have ht := circuitEdges_touching_nonempty hL hd
  have hw (i : Site L) := (H i).rotation_close (r+10)
  change gateInput (matrices r w z) = _ ∧ gateCharge (matrices r w z) ≤ _
  rw [(matrices_eq r w z).1,(matrices_eq r w z).2]
  exact ⟨RotationTable.bitTable_eq ht hz hw,RotationTable.bitCost_le ht hz hw (gate_count L d)⟩

end Paper.EffectTable
