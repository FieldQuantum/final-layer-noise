import Paper.TensorCostLocal

/-! Compute the matrix entry by repeated binary products without building
a matrix of size equal to the full lattice configuration space. -/
set_option autoImplicit false
namespace Paper.TensorCost
open Finset FinalLayer Paper.Circuit Paper.TensorChain Paper.IntegerQuery

variable {L d W : ℕ}
variable (ls : Layers L d) (A : Finset (Site L)) (w : ℕ) (i : Site L)
  (x : Site L → Bool) (s : Bool) (j : ℕ) (a b : Fin (dim w d i))

def bitSlice (W : ℕ) (t : Fin d) : GaussianInt × ℕ :=
  bitProd W ((slice ls j t).map fun g =>
    bitGate W t g (bitAdjacent W w d i j a b g.1) (bitAdjacent W w d i j a b g.2.1))

def bitWires (W : ℕ) : GaussianInt × ℕ :=
  if hj : j < L then bitProd W (List.ofFn fun v : Fin L =>
    bitWire W ls A i x s (v, ⟨j,hj⟩) (bitHistory W w d i a v))
  else (1,0)

def bitGateRows (W : ℕ) : GaussianInt × ℕ :=
  bitProd W (List.ofFn (bitSlice ls w i j a b W))

private def rawSlice (t : Fin d) : GaussianInt × ℕ :=
  chargedProd ((slice ls j t).map fun g =>
    (gate t g (adjacent w d i j a b g.1) (adjacent w d i j a b g.2.1),gateCost L d))

private def rawWires : GaussianInt × ℕ :=
  if hj : j < L then chargedProd (List.ofFn fun v : Fin L =>
    (wire ls A i x s (v, ⟨j,hj⟩) (readWire w d i a v),
      wireCost L d (List.ofFn ls).flatten.length))
  else (1,0)

private def rawGateRows : GaussianInt × ℕ :=
  chargedProd (List.ofFn (rawSlice ls w i j a b))

private theorem bitWires_refines (hr : ReaderFits w d i W)
    (hc : ColumnFits ls A w i x s j W) :
    Refines W (bitWires ls A w i x s j a W) (rawWires ls A w i x s j a) := by
  by_cases hj : j < L
  · simp only [bitWires, rawWires, dif_pos hj]
    apply bitProd_ofFn
    · intro v
      rw [bitHistory_eq i a v hr]
      exact bitWire_refines _ _ _ _ _ _ _
    · simpa only [wireTerms, dif_pos hj] using hc.wireSteps a
  · simp [bitWires, rawWires, hj, Refines]

private theorem bitSlice_refines (hr : ReaderFits w d i W) (hc : ColumnFits ls A w i x s j W)
    (t : Fin d) : Refines W (bitSlice ls w i j a b W t) (rawSlice ls w i j a b t) := by
  unfold bitSlice rawSlice
  apply bitProd_refines
  · intro g hg
    rw [bitAdjacent_eq i j a b _ hr, bitAdjacent_eq i j a b _ hr]
    exact bitGate_refines _ _ _ _ (hc.inputs _ g (List.mem_filter.mp hg).1)
  · exact hc.gateSteps a b t

private theorem rawSlice_value (t : Fin d) :
    (rawSlice ls w i j a b t).1 = (gateTerms ls w i j a b t).prod := by
  simp only [rawSlice, chargedProd_value, List.map_map, Function.comp_def, gateTerms]

private theorem bitGateRows_refines (hr : ReaderFits w d i W)
    (hc : ColumnFits ls A w i x s j W) :
    Refines W (bitGateRows ls w i j a b W) (rawGateRows ls w i j a b) := by
  unfold bitGateRows rawGateRows
  refine bitProd_ofFn _ _ (bitSlice_refines ls A w i x s j a b hr hc) ?_
  simp only [rawSlice_value]
  exact hc.layerSteps a b

def bitKernel (W : ℕ) : CostMatrix (dim w d i) := fun j a b =>
  let wires := bitWires ls A w i x s j a W
  let gates := bitGateRows ls w i j a b W
  let result := Bit.gmul W wires.1 gates.1
  (result.1, wires.2 + gates.2 + result.2 + scanCost L d (List.ofFn ls).flatten.length * opCost W)

theorem bitKernel_refines (hr : ReaderFits w d i W) (hc : ColumnFits ls A w i x s j W) :
    Refines W (bitKernel ls A w i x s W j a b) (chargedKernel ls A w i x s j a b) := by
  let p := bitWires ls A w i x s j a W
  let q := bitGateRows ls w i j a b W
  let P := rawWires ls A w i x s j a
  let Q := rawGateRows ls w i j a b
  have hp : Refines W p P := bitWires_refines ls A w i x s j a hr hc
  have hq : Refines W q Q := bitGateRows_refines ls A w i x s j a b hr hc
  have hp' : mag p.1 < 2^W := by
    rw [hp.1]
    have he : P.1 = (wireTerms ls A w i x s j a).prod := by
      unfold P rawWires wireTerms
      split <;> simp [chargedProd_value, List.map_ofFn, Function.comp_def]
    rw [he]
    exact hc.wireSteps a _ (List.Sublist.refl _)
  have hq' : mag q.1 < 2^W := by
    rw [hq.1]
    have he : Q.1 = (layerTerms ls w i j a b).prod := by
      simp only [Q, rawGateRows, chargedProd_value, List.map_ofFn, Function.comp_def,
        rawSlice_value, layerTerms]
    rw [he]
    exact hc.layerSteps a b _ (List.Sublist.refl _)
  have hm := Bit.gmul_spec hp' hq'
  let c := scanCost L d (List.ofFn ls).flatten.length
  change (Bit.gmul W p.1 q.1).1 = P.1 * Q.1 ∧
    p.2 + q.2 + (Bit.gmul W p.1 q.1).2 + c * opCost W ≤ (P.2+Q.2+1+c) * opCost W
  constructor
  · rw [hm.1,hp.1,hq.1]
  · rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hp.2 hq.2) hm.2) _

end Paper.TensorCost
