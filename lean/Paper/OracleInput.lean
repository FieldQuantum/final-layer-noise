import Paper.ReadoutSeeds
import Mathlib.Data.List.Forall2

/-! Integer oracle input for the physical window sampler.

The request is made once for each *occurrence* of a gate. A reply need not
be a canonical rounding, be unitary, or agree with another reply at the same
exact matrix. We compare the two layer lists in order. All geometric decisions
in the executable selector are insensitive to the replies.
-/

set_option autoImplicit false
namespace Paper.OracleInput
open Finset FinalLayer
open Paper.Circuit Paper.LightCone Paper.Strip Paper.GatePrecision
open Paper.Sampler Paper.FinitePrecision Paper.IntegerQuery Paper.ReadoutSeeds

variable {L d r : ℕ}

abbrev ExactGate (L : ℕ) := Site L × Site L × Gate EdgeSpace
abbrev Input (L d : ℕ) := Fin (circuitEdges L d).length → Code

/-- At precision r we store real and imaginary parts on the grid with r+1
fractional bits. Only an additive error bound is used in the proofs. -/
def Close (r : ℕ) (U : Gate EdgeSpace) (z : Code) : Prop :=
  ∀ a b, ‖U.val a b - coeff r z a b‖ ≤ 1 / (2 : ℝ)^r

def Answers (U : Gates L d) (r : ℕ) (z : Input L d) : Prop :=
  ∀ k, Close r (U k) (z k)

def AtGate (r : ℕ) (z : WordGate L) (g : ExactGate L) : Prop :=
  z.1 = g.1 ∧ z.2.1 = g.2.1 ∧ Close r g.2.2 z.2.2

def Accurate (U : Gates L d) (r : ℕ) (ls : Table L) : Prop :=
  List.Forall₂ (List.Forall₂ (AtGate r)) ls (circuitLayers L d U)

/-- Layer separators for the existing integer query. -/
def cone (ls : Table L) (A : Finset (Site L)) (i : Site L) : Table L :=
  (select (insert i A) ls.reverse).reverse

theorem cone_flatten (ls : Table L) (A : Finset (Site L)) (i : Site L) :
    (cone ls A i).flatten = queries ls A i := rfl

/-- Componentwise additive accuracy implies the complex accuracy contract. -/
theorem close_of_components {U : Gate EdgeSpace} {z : Code}
    (hre : ∀ a b, |(U.val a b).re - (z a b).1 / (2 : ℝ)^(r+1)| ≤ 1 / 2^(r+1))
    (him : ∀ a b, |(U.val a b).im - (z a b).2 / (2 : ℝ)^(r+1)| ≤ 1 / 2^(r+1)) :
    Close r U z := by
  intro a b
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  apply (add_le_add (hre a b) (him a b)).trans
  rw [pow_succ]
  exact le_of_eq (by field_simp; ring)

theorem Close.norm {U : Gate EdgeSpace} {z : Code} (h : Close r U z) (a b : EdgeSpace) :
    ‖coeff r z a b‖ ≤ 2 := by
  have he := (abs_norm_sub_norm_le _ _).trans (h a b)
  have h₁ : 1 / (2 : ℝ)^r ≤ 1 := (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans (by norm_num)
  linarith [(abs_le.mp he).1, Paper.HaarMeasure.unitary_entry_norm_le_one U a b]

theorem Close.size {U : Gate EdgeSpace} {z : Code} (h : Close r U z) (a b : EdgeSpace) :
    max (z a b).1.natAbs (z a b).2.natAbs ≤ 2^(r+2) := by
  have aux (k : ℤ) (hk : |(k : ℝ) / (2 : ℝ)^(r+1)| ≤ 2) :
      k.natAbs ≤ 2^(r+2) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^(r+1)),
      div_le_iff₀ (by positivity), ← Int.cast_abs, ← Int.cast_natAbs, mul_comm, ← pow_succ] at hk
    exact_mod_cast hk
  exact max_le (aux _ ((Complex.abs_re_le_norm _).trans (h.norm a b)))
    (aux _ ((Complex.abs_im_le_norm _).trans (h.norm a b)))

/-- The physical order of all wires, retaining separate occurrences of each
matching, can be generated without referring to matrix values. -/
theorem circuit_edges (U : Gates L d) :
    (circuitLayers L d U).map (List.map fun g => (g.1, g.2.1)) =
      ((List.range d).map fun t => matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩) := by
  unfold circuitLayers
  dsimp only
  generalize (List.range d).map (fun t => matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩) = es
  generalize (0 : ℕ) = off
  induction es generalizing off with
  | nil => rfl
  | cons l es ih =>
    refine congrArg₂ List.cons ?_ (ih (off + l.length))
    apply List.ext_getElem
    · simp
    · intro j _ _
      simp

theorem edges_of_related {ls : Table L} {gs : List (Layer L)}
    (h : List.Forall₂ (List.Forall₂ (AtGate r)) ls gs) :
    ls.map (List.map fun g => (g.1, g.2.1)) = gs.map (List.map fun g => (g.1, g.2.1)) := by
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply h.imp
  intro l g hlg
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hlg.imp fun _ _ he => Prod.ext he.1 he.2.1

variable {U : Gates L d} {ls : Table L}

theorem table_edges (h : Accurate U r ls) :
    ls.map (List.map fun g => (g.1, g.2.1)) =
      (circuitLayers L d U).map (List.map fun g => (g.1, g.2.1)) :=
  edges_of_related h

theorem table_length (h : Accurate U r ls) : ls.length = d :=
  (List.Forall₂.length_eq h).trans (circuitLayers_length L d U)

theorem table_count (h : Accurate U r ls) : ls.flatten.length ≤ d * (L * L) := by
  have he := (List.rel_flatten h).length_eq
  rw [circuitLayers_flatten, zipGates, List.length_map, List.length_finRange] at he
  exact he.le.trans (gate_count L d)

theorem select_related {gs : List (Layer L)}
    (h : List.Forall₂ (List.Forall₂ (AtGate r)) ls gs) (A : Finset (Site L)) :
    List.Forall₂ (List.Forall₂ (AtGate r)) (select A ls) (backwardConeAux A gs) := by
  induction h generalizing A with
  | nil => exact .nil
  | cons hg _ ih =>
    rw [select, backwardConeAux]
    refine .cons (List.rel_filter ?_ hg) (ih _)
    intro z g hz
    simp only [decide_eq_true_eq, hz.1, hz.2.1]

theorem cone_related (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    List.Forall₂ (List.Forall₂ (AtGate r)) (cone ls A i)
      (backwardCone (insert i A) (circuitLayers L d U)) :=
  List.rel_reverse (select_related (List.rel_reverse h) (insert i A))

theorem cone_edges (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    (cone ls A i).map (List.map fun g => (g.1, g.2.1)) =
      (backwardCone (insert i A) (circuitLayers L d U)).map (List.map fun g => (g.1, g.2.1)) :=
  edges_of_related (cone_related h A i)

theorem query_related (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    List.Forall₂ (AtGate r) (queries ls A i) (gatesOn U A i) :=
  List.rel_flatten (cone_related h A i)

theorem cone_length (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    (cone ls A i).length = d := by
  have aux (t : Table L) (B : Finset (Site L)) : (select B t).length = t.length := by
    induction t generalizing B with
    | nil => rfl
    | cons l t ih => simp only [select, List.length_cons, ih]
  simp only [cone, List.length_reverse, aux, table_length h]

theorem cone_count (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    (cone ls A i).flatten.length ≤ d * (L * L) := by
  rw [cone_flatten, (query_related h A i).length_eq]
  have hs := (cone_sublist (circuitLayers L d U) (insert i A)).length_le
  rw [circuitLayers_flatten, zipGates, List.length_map, List.length_finRange] at hs
  exact hs.trans (gate_count L d)

theorem get_exact {gs : Layer L} {zs : List (WordGate L)}
    (h : List.Forall₂ (AtGate r) zs gs) {z : WordGate L} (hz : z ∈ zs) :
    ∃ g ∈ gs, AtGate r z g := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
  have hg : j < gs.length := h.length_eq ▸ hj
  exact ⟨gs[j], List.getElem_mem hg, h.get hj hg⟩

theorem table_code_size (h : Accurate U r ls) :
    ∀ g ∈ ls.flatten, ∀ a b, max (g.2.2 a b).1.natAbs (g.2.2 a b).2.natAbs ≤ 2^(r+2) := by
  intro g hg
  obtain ⟨_, _, he⟩ := get_exact (List.rel_flatten h) hg
  exact he.2.2.size

theorem cone_code_size (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    ∀ g ∈ (cone ls A i).flatten, ∀ a b,
      max (g.2.2 a b).1.natAbs (g.2.2 a b).2.natAbs ≤ 2^(r+2) := by
  intro g hg
  obtain ⟨_, _, he⟩ := get_exact (query_related h A i) hg
  exact he.2.2.size

theorem cone_adj (h : Accurate U r ls) (A : Finset (Site L)) (i : Site L) :
    ∀ g ∈ (cone ls A i).flatten, gridDist g.1 g.2.1 ≤ 1 := by
  intro g hg
  obtain ⟨e, he, hz⟩ := get_exact (query_related h A i) hg
  have hm := (cone_sublist (circuitLayers L d U) (insert i A)).subset he
  obtain ⟨l, hl, he'⟩ := List.mem_flatten.mp hm
  rw [hz.1, hz.2.1, ((circuitLayers_valid L d U l hl).1 e he').2]

theorem cone_inside (h : Accurate U r ls) (T : Finset (Site L)) (w : ℕ) (i : Site L) :
    ∀ g ∈ (cone ls (retainedWindow T w i) i).flatten,
      g.1 ∈ ball (insert i (windowOf w i)) d ∧ g.2.1 ∈ ball (insert i (windowOf w i)) d := by
  intro g hg
  obtain ⟨e, he, hz⟩ := get_exact (query_related h (retainedWindow T w i) i) hg
  rw [hz.1, hz.2.1]
  exact query_inside U T w i (e.1, e.2.1) (List.mem_map.mpr ⟨e, he, rfl⟩)

end Paper.OracleInput
