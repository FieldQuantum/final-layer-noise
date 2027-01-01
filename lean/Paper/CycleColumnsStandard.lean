import Paper.CycleColumnsArithmetic
import Paper.TensorChainAccuracy

/-!
# Specialization of the matching schedule

The original gate indexing and order are preserved, down to layer
boundaries, by the arbitrary-schedule construction. With floor answers
the input cache supplies exactly the canonical table.
-/

set_option autoImplicit false
namespace Paper.CycleColumns
open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.ReadoutSeeds
open Paper.CycleCircuit Paper.CyclePrecision
open Paper.GatePrecision (entry encode inputs precision)
open Paper.OracleInput (attachCodes)
noncomputable section

variable {σ : ℕ → Fin 4} {L d r b : ℕ}

private theorem partition_unique {α β : Type} (f : α → β) (x y : List (List α))
    (he : x.map (List.map f) = y.map (List.map f)) (hf : x.flatten = y.flatten) :
    x = y := by
  induction x generalizing y with
  | nil => simpa using he
  | cons l x ih =>
    cases y with
    | nil => simp at he
    | cons m y =>
      simp only [List.map_cons, List.cons.injEq] at he
      have hl : l.length = m.length := by simpa using congrArg List.length he.1
      rw [List.flatten_cons, List.flatten_cons] at hf
      have hm : l = m := by
        calc
          l = (l ++ x.flatten).take l.length := by simp
          _ = (m ++ y.flatten).take m.length := by rw [hf, hl]
          _ = m := by simp
      subst m
      exact congrArg (l :: ·) (ih y he.2 (List.append_cancel_left hf))

theorem standard_layers (U : Gates standard L d) :
    layers standard L d U = circuitLayers L d U :=
  partition_unique (fun g => (g.1, g.2.1)) _ _
    ((layers_spec _ _ _ U).1.trans (OracleInput.circuit_edges U).symm)
    ((layers_flatten _ _ _ U).trans (circuitLayers_flatten L d U).symm)

theorem standard_accurate (U : Gates standard L d) (r : ℕ) (ls : Table L) :
    Accurate U r ls ↔ OracleInput.Accurate U r ls := by
  unfold Accurate OracleInput.Accurate
  rw [standard_layers]

theorem standard_gatesOn (U : Gates standard L d) (A : Finset (Site L)) (i : Site L) :
    gatesOn U A i = GatePrecision.gatesOn U A i := by
  unfold gatesOn GatePrecision.gatesOn
  rw [standard_layers]

theorem standard_fromInput (z : Input standard L d) (w g u : ℕ) (seed : Seed L b) :
    fromInput z w g u seed = OracleInput.fromInput z w g u seed := rfl

private theorem attach_entries (ls : List (List (Occurrence L))) (r : ℕ) :
    attachCodes (ls.map (List.map fun g => (g.1, g.2.1)))
      (ls.flatten.map fun g => encode r g.2.2) = ls.map (List.map (entry r)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatten_cons, List.map_cons, List.map_cons, attachCodes,
      List.length_map, ← List.map_take, ← List.map_drop]
    simp only [List.take_left, List.drop_left, ih]
    congr 1
    clear ih
    induction l with
    | nil => rfl
    | cons g l ih => exact congrArg (entry r g :: ·) ih

theorem build_entries (U : Gates σ L d) (r : ℕ) :
    build (fun k => encode r (U k)) = (layers σ L d U).map (List.map (entry r)) := by
  rw [← attach_entries, (layers_spec _ _ _ U).1, layers_flatten, zipGates, List.map_map]
  rfl

theorem canonical_build (U : Gates standard L d) (m : ℕ) :
    OracleInput.build (inputs (precision L d m) U) = table U m := by
  change build (σ := standard) (L := L) (d := d)
    (fun k => encode (precision L d m) (U k)) = _
  rw [build_entries, standard_layers]
  rfl

theorem canonical_arithmetic (U : Gates standard L d) (m : ℕ) (hd : 1 ≤ d)
    (T : Finset (Site L)) (w : ℕ) (records : Site L → Site L → Bool) :
    totalArithmetic (table U m) T w records ≤ 2 * (L*L) * (L+2) * 2 ^ (60*d*(w+d)) :=
  S2_arithmetic ((standard_accurate U _ _).mpr (TensorChain.table_accurate U m)) hd T w records

end
end Paper.CycleColumns
