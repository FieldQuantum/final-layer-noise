import Paper.OracleInput

/-! Assembly of the integer table from arbitrary gate-by-index dyadic answers. -/

set_option autoImplicit false
namespace Paper.OracleInput
open Finset FinalLayer
open Paper.Circuit Paper.LightCone Paper.Strip Paper.GatePrecision
open Paper.Sampler Paper.FinitePrecision Paper.IntegerQuery Paper.ReadoutSeeds

variable {L d r : ℕ}

/-- Enumerate the actual matching schedule in order. -/
def layout (L d : ℕ) : List (List (Site L × Site L)) :=
  (List.range d).map fun t => matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩

/-- Zip the incoming stream with a sequence of matching layers, consuming
exactly the length of each layer before reading the next. -/
def attachCodes : List (List (Site L × Site L)) → List Code → Table L
  | [], _ => []
  | l :: ls, z =>
    (l.zipWith (fun e c => (e.1, e.2, c)) (z.take l.length)) ::
      attachCodes ls (z.drop l.length)

/-- One cacheable table for all masks, targets, and outcomes. -/
def build (z : Input L d) : Table L :=
  attachCodes (layout L d) ((List.finRange (circuitEdges L d).length).map z)

def Matches (r : ℕ) (z : Code) (g : ExactGate L) : Prop :=
  Close r g.2.2 z

private theorem match_layer {gs : Layer L} {zs : List Code}
    (h : List.Forall₂ (Matches r) zs gs) :
    List.Forall₂ (AtGate r)
      ((gs.map fun g => (g.1, g.2.1)).zipWith (fun e c => (e.1, e.2, c)) zs) gs := by
  induction h with
  | nil => exact .nil
  | cons hh _ ih => exact .cons ⟨rfl, rfl, hh⟩ ih

theorem attach_related (gs : List (Layer L)) {zs : List Code}
    (h : List.Forall₂ (Matches r) zs gs.flatten) :
    List.Forall₂ (List.Forall₂ (AtGate r))
      (attachCodes (gs.map (List.map fun g => (g.1, g.2.1))) zs) gs := by
  induction gs generalizing zs with
  | nil => exact .nil
  | cons l gs ih =>
    rw [List.flatten_cons] at h
    rw [List.map_cons, attachCodes, List.length_map]
    exact .cons (match_layer (List.forall₂_take_append _ _ _ h))
      (ih (List.forall₂_drop_append _ _ _ h))

theorem build_accurate {U : Gates L d} {z : Input L d} (h : Answers U r z) :
    Accurate U r (build z) := by
  unfold Accurate build layout
  rw [← circuit_edges U]
  apply attach_related
  rw [circuitLayers_flatten, zipGates, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  exact fun k _ => h k

theorem canonical_answers (U : Gates L d) (r : ℕ) : Answers U r (inputs r U) :=
  fun k => coeff_error r (U k)

theorem build_exists (U : Gates L d) (r : ℕ) :
    ∃ z : Input L d, Answers U r z ∧ Accurate U r (build z) :=
  ⟨inputs r U, canonical_answers U r, build_accurate (canonical_answers U r)⟩

theorem layout_length (L d : ℕ) : (layout L d).length = d := by
  simp [layout]

theorem layout_flatten (L d : ℕ) : (layout L d).flatten = circuitEdges L d := by
  simp [layout, circuitEdges, List.flatMap_def]

theorem input_count (L d : ℕ) :
    Fintype.card (Fin (circuitEdges L d).length × EdgeSpace × EdgeSpace) ≤
      16 * d * (L * L) := by
  simp only [Fintype.card_prod, Fintype.card_fin, EdgeSpace, Qubit]
  exact (Nat.mul_le_mul_right _ (gate_count L d)).trans (le_of_eq (by ring))

end Paper.OracleInput
