import Paper.Seeded.SeedSampler
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite inputs to the column algorithm

The executable operations below never inspect a real gate. The entire list of
integer layers is supplied once. Each query recomputes its own cone after the
mask has been sampled. In particular there is no advice table indexed by masks.
-/
set_option autoImplicit false

namespace Paper.Seeded.ColumnInput
open Finset FinalLayer Paper.Seeded.Circuit Paper.Seeded.GatePrecision Paper.Seeded.Sampler
open Paper.Seeded.IntegerQuery Paper.Seeded.LightCone Paper.Seeded.FinitePrecision Paper.Seeded.Strip

variable {L d : ℕ}

abbrev Layers (L : ℕ) := List (List (WordGate L))

def restrictRev : Finset (Site L) → Layers L → Layers L
  | _, [] => []
  | C, l :: ls =>
    (l.filter fun g => decide (g.1 ∈ C ∨ g.2.1 ∈ C)) :: restrictRev (ball C 1) ls

def cone (gs : Layers L) (A : Finset (Site L)) (i : Site L) : List (WordGate L) :=
  (restrictRev (insert i A) gs.reverse).reverse.flatten

/-- This is the specification of the finite array, not a step of the sampler. -/
noncomputable def encoded (U : Gates L d) (m : ℕ) : Layers L :=
  (circuitLayers L d U).map (List.map (entry (precision L d m)))

theorem restrictRev_map (C : Finset (Site L)) (ls : List (Layer L)) (p : ℕ) :
    restrictRev C (ls.map (List.map (entry p))) =
      (backwardConeAux C ls).map (List.map (entry p)) := by
  induction ls generalizing C with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, restrictRev, backwardConeAux, List.filter_map, ih]
    rfl

theorem cone_eq (U : Gates L d) (m : ℕ) (A : Finset (Site L)) (i : Site L) :
    cone (encoded U m) A i = query U m A i := by
  unfold cone encoded query gatesOn backwardCone
  rw [← List.map_reverse, restrictRev_map, List.map_flatten, List.map_reverse]

theorem input_shape (U : Gates L d) (m : ℕ) :
    (encoded U m).length = d ∧ (encoded U m).flatten.length ≤ d * (L*L) := by
  unfold encoded
  rw [List.length_map, circuitLayers_length, ← List.map_flatten, List.length_map,
    circuitLayers_flatten, zipGates, List.length_map, List.length_finRange]
  exact ⟨rfl,gate_count _ _⟩

/-- Four bits encode the two output wires, once each for ket and bra. -/
abbrev Column (H : ℕ) := Fin H → EdgeSpace × EdgeSpace

def index (H : ℕ) : Column H ≃ Fin (16^H) :=
  (Equiv.arrowCongr (Equiv.refl _)
    ((Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv)).trans
      finFunctionFinEquiv

/-- Enumerate just one column. Digit t is read by division by 16^t modulo 16. -/
def alphabet (H : ℕ) : List (Column H) := (List.finRange (16^H)).map (index H).symm

theorem alphabet_nodup (H : ℕ) : (alphabet H).Nodup :=
  (List.nodup_finRange _).map (index H).symm.injective

theorem alphabet_full {H : ℕ} (a : Column H) : a ∈ alphabet H :=
  List.mem_map.mpr ⟨index H a, List.mem_finRange _, (index H).symm_apply_apply _⟩

theorem alphabet_length (H : ℕ) : (alphabet H).length = 16^H := by
  simp [alphabet]

theorem alphabet_card (H : ℕ) : Fintype.card (Column H) = 16^H := by
  rw [Fintype.card_congr (index H), Fintype.card_fin]

/-- Avoid even integer division when drawing the conditional bit. -/
def threshold (b u v r : ℕ) : Bool :=
  if u + v = 0 then decide (2^b < (r + 1) * 2)
  else decide (u * 2^b < (r+1) * (u+v))

theorem threshold_eq (b u v r : ℕ) :
    threshold b u v r = decide (tickets b u v ≤ r) := by
  have lt (x y : ℕ) (hy : 0 < y) : x / y ≤ r ↔ x < (r+1) * y :=
    Nat.lt_succ_iff.symm.trans (Nat.div_lt_iff_lt_mul hy)
  unfold threshold tickets
  split
  · simp only [lt _ _ (by decide : 0 < 2)]
  · rename_i h
    simp only [lt _ _ (Nat.pos_of_ne_zero h)]

end Paper.Seeded.ColumnInput
