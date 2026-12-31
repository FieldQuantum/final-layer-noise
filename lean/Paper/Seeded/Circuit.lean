import Mathlib.Data.List.FinRange
import Paper.HaarMeasure
import FinalLayer.Walsh
import FinalLayer.ManySwap

/-!
# Concrete 2D Shallow Four-Matching Quantum Circuit and Born Distribution

This module formalizes Definition 1 (`def:model`) of the paper directly:
- Open `L × L` square lattice `Site L := Fin L × Fin L` (`n = L²` qubits);
- The four nearest-neighbor matchings (horizontal even/odd, vertical odd/even),
  proved to be pairwise vertex-disjoint matchings covering every grid edge;
- Depth-`d` circuit schedule repeating the four matchings in fixed order;
- Concrete `2^n`-dimensional state space `State V := Config V → ℂ`, unitary
  1-qubit and 2-qubit gate actions, commutation of disjoint gates, absorption
  of single-qubit output rotations into the last touching 2-qubit gate;
- Concrete Born probability distribution `circuitBorn L d U` and its exact
  Walsh–Pauli identity `walsh (bornProb ψ) A = (innerState ψ (applyZ A ψ)).re`.
-/

set_option autoImplicit false
namespace Paper.Seeded.Circuit
open Finset Matrix MeasureTheory FinalLayer Paper.HaarMeasure
open scoped Kronecker
noncomputable section

/-! ## 1. Open Square Lattice and Four Nearest-Neighbor Matchings -/

/-- Qubit coordinates on the open `L × L` square grid. -/
abbrev Site (L : ℕ) := Fin L × Fin L

/-- Graph (`ℓ¹`) distance on the open `L × L` square grid. -/
def gridDist {L : ℕ} (x y : Site L) : ℕ :=
  Int.natAbs ((x.1 : ℤ) - y.1) + Int.natAbs ((x.2 : ℤ) - y.2)

theorem gridDist_self {L : ℕ} (x : Site L) : gridDist x x = 0 := by
  simp [gridDist]

theorem gridDist_symm {L : ℕ} (x y : Site L) : gridDist x y = gridDist y x := by
  unfold gridDist
  rw [← Int.natAbs_neg ((x.1 : ℤ) - y.1), neg_sub,
      ← Int.natAbs_neg ((x.2 : ℤ) - y.2), neg_sub]

theorem gridDist_triangle {L : ℕ} (x y z : Site L) :
    gridDist x z ≤ gridDist x y + gridDist y z := by
  unfold gridDist
  have h1 : Int.natAbs ((x.1 : ℤ) - z.1) ≤
      Int.natAbs ((x.1 : ℤ) - y.1) + Int.natAbs ((y.1 : ℤ) - z.1) := by
    have : ((x.1 : ℤ) - z.1) = ((x.1 : ℤ) - y.1) + ((y.1 : ℤ) - z.1) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  have h2 : Int.natAbs ((x.2 : ℤ) - z.2) ≤
      Int.natAbs ((x.2 : ℤ) - y.2) + Int.natAbs ((y.2 : ℤ) - z.2) := by
    have : ((x.2 : ℤ) - z.2) = ((x.2 : ℤ) - y.2) + ((y.2 : ℤ) - z.2) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  omega

/-- Horizontal edges of parity `p ∈ {0, 1}` on the `L × L` grid. -/
def horizMatching (L : ℕ) (p : ℕ) : List (Site L × Site L) :=
  (List.finRange L).flatMap fun r =>
    (List.finRange L).filterMap fun c =>
      if h : c.1 % 2 = p ∧ c.1 + 1 < L then
        some ((r, c), (r, ⟨c.1 + 1, h.2⟩))
      else none

/-- Vertical edges of parity `p ∈ {0, 1}` on the `L × L` grid. -/
def vertMatching (L : ℕ) (p : ℕ) : List (Site L × Site L) :=
  (List.finRange L).flatMap fun r =>
    (List.finRange L).filterMap fun c =>
      if h : r.1 % 2 = p ∧ r.1 + 1 < L then
        some ((r, c), (⟨r.1 + 1, h.2⟩, c))
      else none

/-- The four nearest-neighbor matchings in fixed order (arXiv Fig. 1a).
Rows and columns start at zero at the top left. The cycle is H0, H1, V1, V0.
The lower two rows of the 3 × 3 example interact in layer 3. -/
def matchingEdges (L : ℕ) (r : Fin 4) : List (Site L × Site L) :=
  match r.1 with
  | 0 => horizMatching L 0
  | 1 => horizMatching L 1
  | 2 => vertMatching L 1
  | _ => vertMatching L 0

theorem mem_horizMatching {L p : ℕ} {e : Site L × Site L} :
    e ∈ horizMatching L p ↔
      e.1.1 = e.2.1 ∧ e.1.2.1 % 2 = p ∧ e.1.2.1 + 1 = e.2.2.1 := by
  simp only [horizMatching, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨r, c, h⟩
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, hc.1, rfl⟩
  · rintro ⟨hr, hp, hc⟩
    refine ⟨e.1.1, e.1.2, ?_⟩
    have hlt : e.1.2.1 + 1 < L := by omega
    rw [dif_pos ⟨hp, hlt⟩, Option.some.injEq]
    exact Prod.ext rfl (Prod.ext hr (Fin.ext hc))

theorem mem_vertMatching {L p : ℕ} {e : Site L × Site L} :
    e ∈ vertMatching L p ↔
      e.1.2 = e.2.2 ∧ e.1.1.1 % 2 = p ∧ e.1.1.1 + 1 = e.2.1.1 := by
  simp only [vertMatching, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨r, c, h⟩
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, hc.1, rfl⟩
  · rintro ⟨hc, hp, hr⟩
    refine ⟨e.1.1, e.1.2, ?_⟩
    have hlt : e.1.1.1 + 1 < L := by omega
    rw [dif_pos ⟨hp, hlt⟩, Option.some.injEq]
    exact Prod.ext rfl (Prod.ext (Fin.ext hr) hc)

/-- Every edge in any of the four matchings connects distinct nearest neighbors (`gridDist = 1`). -/
theorem matchingEdges_proper {L : ℕ} {r : Fin 4} {e : Site L × Site L}
    (he : e ∈ matchingEdges L r) : e.1 ≠ e.2 ∧ gridDist e.1 e.2 = 1 := by
  fin_cases r <;> simp only [matchingEdges, Fin.val_zero, Fin.val_one, Fin.val_two,
    mem_horizMatching, mem_vertMatching] at he
  · rcases he with ⟨hr, _, hc⟩
    refine ⟨fun h => by rw [h] at hc; omega, ?_⟩
    unfold gridDist; rw [hr]; omega
  · rcases he with ⟨hr, _, hc⟩
    refine ⟨fun h => by rw [h] at hc; omega, ?_⟩
    unfold gridDist; rw [hr]; omega
  · rcases he with ⟨hc, _, hr⟩
    refine ⟨fun h => by rw [h] at hr; omega, ?_⟩
    unfold gridDist; rw [hc]; omega
  · rcases he with ⟨hc, _, hr⟩
    refine ⟨fun h => by rw [h] at hr; omega, ?_⟩
    unfold gridDist; rw [hc]; omega

private lemma horiz_disjoint {L p : ℕ} {e₁ e₂ : Site L × Site L}
    (h1 : e₁ ∈ horizMatching L p) (h2 : e₂ ∈ horizMatching L p) (hne : e₁ ≠ e₂) :
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
  rcases e₁ with ⟨⟨r1, c1⟩, ⟨r1', c1'⟩⟩
  rcases e₂ with ⟨⟨r2, c2⟩, ⟨r2', c2'⟩⟩
  rw [mem_horizMatching] at h1 h2
  simp only at h1 h2
  rcases h1 with ⟨hr1, hp1, hc1⟩
  rcases h2 with ⟨hr2, hp2, hc2⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp only [Prod.mk.injEq, Fin.ext_iff] at h
  · apply hne
    exact Prod.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      (Prod.ext (by rw [← hr1, ← hr2]; exact Fin.ext h.1) (Fin.ext (by dsimp only; omega)))
  · omega
  · omega
  · apply hne
    exact Prod.ext (Prod.ext (by rw [hr1, hr2]; exact Fin.ext h.1) (Fin.ext (by dsimp only; omega)))
      (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

private lemma vert_disjoint {L p : ℕ} {e₁ e₂ : Site L × Site L}
    (h1 : e₁ ∈ vertMatching L p) (h2 : e₂ ∈ vertMatching L p) (hne : e₁ ≠ e₂) :
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
  rcases e₁ with ⟨⟨r1, c1⟩, ⟨r1', c1'⟩⟩
  rcases e₂ with ⟨⟨r2, c2⟩, ⟨r2', c2'⟩⟩
  rw [mem_vertMatching] at h1 h2
  simp only at h1 h2
  rcases h1 with ⟨hc1, hp1, hr1⟩
  rcases h2 with ⟨hc2, hp2, hr2⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp only [Prod.mk.injEq, Fin.ext_iff] at h
  · apply hne
    exact Prod.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      (Prod.ext (Fin.ext (by dsimp only; omega)) (by rw [← hc1, ← hc2]; exact Fin.ext h.2))
  · omega
  · omega
  · apply hne
    exact Prod.ext (Prod.ext (Fin.ext (by dsimp only; omega)) (by rw [hc1, hc2]; exact Fin.ext h.2))
      (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

/-- Distinct edges in the same matching layer are vertex-disjoint. -/
theorem matchingEdges_disjoint {L : ℕ} {r : Fin 4} {e₁ e₂ : Site L × Site L}
    (h1 : e₁ ∈ matchingEdges L r) (h2 : e₂ ∈ matchingEdges L r) (hne : e₁ ≠ e₂) :
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
  fin_cases r
  · exact horiz_disjoint h1 h2 hne
  · exact horiz_disjoint h1 h2 hne
  · exact vert_disjoint h1 h2 hne
  · exact vert_disjoint h1 h2 hne

/-- Every nearest-neighbor pair on the `L × L` grid is covered by one of the four matchings. -/
theorem matchingEdges_cover_nn {L : ℕ} {x y : Site L} (h : gridDist x y = 1) :
    ∃ r : Fin 4, (x, y) ∈ matchingEdges L r ∨ (y, x) ∈ matchingEdges L r := by
  rcases x with ⟨rx, cx⟩
  rcases y with ⟨ry, cy⟩
  unfold gridDist at h
  simp only at h
  have h1 : (rx.1 = ry.1 ∧ (cx.1 + 1 = cy.1 ∨ cy.1 + 1 = cx.1)) ∨
      (cx.1 = cy.1 ∧ (rx.1 + 1 = ry.1 ∨ ry.1 + 1 = rx.1)) := by omega
  rcases h1 with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
  · have hrf : rx = ry := Fin.ext hr
    by_cases hp : cx.1 % 2 = 0
    · exact ⟨0, Or.inl (mem_horizMatching.mpr ⟨hrf, hp, hc⟩)⟩
    · exact ⟨1, Or.inl (mem_horizMatching.mpr ⟨hrf, by dsimp only; omega, hc⟩)⟩
  · have hrf : ry = rx := Fin.ext hr.symm
    by_cases hp : cy.1 % 2 = 0
    · exact ⟨0, Or.inr (mem_horizMatching.mpr ⟨hrf, hp, hc⟩)⟩
    · exact ⟨1, Or.inr (mem_horizMatching.mpr ⟨hrf, by dsimp only; omega, hc⟩)⟩
  · have hcf : cx = cy := Fin.ext hc
    by_cases hp : rx.1 % 2 = 0
    · exact ⟨3, Or.inl (mem_vertMatching.mpr ⟨hcf, hp, hr⟩)⟩
    · exact ⟨2, Or.inl (mem_vertMatching.mpr ⟨hcf, by dsimp only; omega, hr⟩)⟩
  · have hcf : cy = cx := Fin.ext hc.symm
    by_cases hp : ry.1 % 2 = 0
    · exact ⟨3, Or.inr (mem_vertMatching.mpr ⟨hcf, hp, hr⟩)⟩
    · exact ⟨2, Or.inr (mem_vertMatching.mpr ⟨hcf, by dsimp only; omega, hr⟩)⟩

/-- Depth-`d` gate list on the `L × L` open square grid, repeating the four matchings. -/
def circuitEdges (L d : ℕ) : List (Site L × Site L) :=
  (List.range d).flatMap fun t => matchingEdges L ⟨t % 4, Nat.mod_lt t (by decide)⟩

theorem circuitEdges_proper {L d : ℕ} {e : Site L × Site L} (he : e ∈ circuitEdges L d) :
    e.1 ≠ e.2 ∧ gridDist e.1 e.2 = 1 := by
  simp only [circuitEdges, List.mem_flatMap, List.mem_range] at he
  rcases he with ⟨t, _, ht⟩
  exact matchingEdges_proper ht

/-- For `L ≥ 2` and `d ≥ 2`, every qubit on the `L × L` grid is touched by at least
one gate in the depth-`d` four-matching circuit. -/
theorem circuitEdges_wire_touched {L d : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d) (x : Site L) :
    ∃ k : Fin (circuitEdges L d).length,
      ((circuitEdges L d).get k).1 = x ∨ ((circuitEdges L d).get k).2 = x := by
  rcases x with ⟨rx, cx⟩
  have hex : ∃ e ∈ circuitEdges L d, e.1 = (rx, cx) ∨ e.2 = (rx, cx) := by
    by_cases hlt : cx.1 + 1 < L
    · let y : Site L := (rx, ⟨cx.1 + 1, hlt⟩)
      by_cases hp : cx.1 % 2 = 0
      · refine ⟨((rx, cx), y), ?_, Or.inl rfl⟩
        simp only [circuitEdges, List.mem_flatMap, List.mem_range]
        exact ⟨0, by omega, mem_horizMatching.mpr ⟨rfl, hp, rfl⟩⟩
      · refine ⟨((rx, cx), y), ?_, Or.inl rfl⟩
        simp only [circuitEdges, List.mem_flatMap, List.mem_range]
        exact ⟨1, by omega, mem_horizMatching.mpr ⟨rfl, by dsimp only; omega, rfl⟩⟩
    · have hpos : 0 < cx.1 := by omega
      let y : Site L := (rx, ⟨cx.1 - 1, by omega⟩)
      by_cases hp : (cx.1 - 1) % 2 = 0
      · refine ⟨(y, (rx, cx)), ?_, Or.inr rfl⟩
        simp only [circuitEdges, List.mem_flatMap, List.mem_range]
        exact ⟨0, by omega, mem_horizMatching.mpr ⟨rfl, hp, by simp only [y]; omega⟩⟩
      · refine ⟨(y, (rx, cx)), ?_, Or.inr rfl⟩
        simp only [circuitEdges, List.mem_flatMap, List.mem_range]
        exact ⟨1, by omega, mem_horizMatching.mpr ⟨rfl, by simp only [y]; omega, by simp only [y]; omega⟩⟩
  rcases hex with ⟨e, he, htouch⟩
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp he
  exact ⟨k, htouch⟩

/-! ## 2. Concrete `2^n`-Dimensional Hilbert Space and Gate Operators -/

/-- State vector on a finite register `V` of qubits (`(ℂ²)⊗|V|`). -/
abbrev State (V : Type) := Config V → ℂ

/-- Standard inner product `⟨ψ | φ⟩` on `State V`. -/
def innerState {V : Type} [DecidableEq V] [Fintype V] (ψ φ : State V) : ℂ :=
  ∑ x : Config V, star (ψ x) * φ x

/-- Squared Euclidean norm `‖ψ‖²` on `State V`. -/
def normSqState {V : Type} [DecidableEq V] [Fintype V] (ψ : State V) : ℝ :=
  ∑ x : Config V, ‖ψ x‖ ^ 2

theorem innerState_self_re {V : Type} [DecidableEq V] [Fintype V] (ψ : State V) :
    (innerState ψ ψ).re = normSqState ψ := by
  unfold innerState normSqState
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Computational basis product input state `|0^n⟩`. -/
def ketZero (V : Type) [DecidableEq V] [Fintype V] : State V :=
  fun x => if x = (fun _ => (0 : Qubit)) then 1 else 0

theorem ketZero_normSq (V : Type) [DecidableEq V] [Fintype V] :
    normSqState (ketZero V) = 1 := by
  unfold normSqState ketZero
  rw [Finset.sum_eq_single (fun _ => (0 : Qubit))]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (mem_univ _) h

/-- Single-qubit gate `W ∈ U(2)` acting on wire `v`. -/
def applySingle {V : Type} [DecidableEq V] (v : V) (W : Gate Qubit) (ψ : State V) : State V :=
  fun x => ∑ a : Qubit, W.val (x v) a * ψ (Function.update x v a)

/-- Two-qubit gate `U ∈ U(4)` acting on edge `e = (e.1, e.2)`. -/
def applyGate {V : Type} [DecidableEq V] (e : V × V) (U : Gate EdgeSpace) (ψ : State V) : State V :=
  fun x => ∑ a : EdgeSpace, U.val (x e.1, x e.2) a *
    ψ (Function.update (Function.update x e.2 a.2) e.1 a.1)

private lemma kronecker_star (A B : Mat Qubit) :
    star (A ⊗ₖ B) = star A ⊗ₖ star B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.star_apply, Matrix.kroneckerMap_apply, star_mul']

/-- Lifting a 1-qubit unitary `W ∈ U(2)` to the left wire of `U(4)`: `W ⊗ I`. -/
def liftLeft (W : Gate Qubit) : Gate EdgeSpace :=
  ⟨W.val ⊗ₖ (1 : Mat Qubit), by
    rw [unitary.mem_iff]
    constructor
    · rw [kronecker_star, star_one, ← Matrix.mul_kronecker_mul,
          (unitary.mem_iff.mp W.prop).1, one_mul, Matrix.one_kronecker_one]
    · rw [kronecker_star, star_one, ← Matrix.mul_kronecker_mul,
          (unitary.mem_iff.mp W.prop).2, one_mul, Matrix.one_kronecker_one]⟩

/-- Lifting a 1-qubit unitary `W ∈ U(2)` to the right wire of `U(4)`: `I ⊗ W`. -/
def liftRight (W : Gate Qubit) : Gate EdgeSpace :=
  ⟨(1 : Mat Qubit) ⊗ₖ W.val, by
    rw [unitary.mem_iff]
    constructor
    · rw [kronecker_star, star_one, ← Matrix.mul_kronecker_mul,
          (unitary.mem_iff.mp W.prop).1, one_mul, Matrix.one_kronecker_one]
    · rw [kronecker_star, star_one, ← Matrix.mul_kronecker_mul,
          (unitary.mem_iff.mp W.prop).2, one_mul, Matrix.one_kronecker_one]⟩

/-- Action of a Pauli-`Z` string `Z_A` on a state vector. -/
def applyZ {V : Type} [DecidableEq V] (A : Finset V) (ψ : State V) : State V :=
  fun x => ((∏ v ∈ A, if x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) * ψ x

variable {V : Type} [DecidableEq V]

theorem applySingle_one (v : V) (ψ : State V) : applySingle v 1 ψ = ψ := by
  funext x
  unfold applySingle
  change ∑ a : Qubit, (1 : Mat Qubit) (x v) a * ψ (Function.update x v a) = ψ x
  rw [Finset.sum_eq_single (x v)]
  · simp [Function.update_eq_self]
  · intro a _ ha; simp [Matrix.one_apply, Ne.symm ha]
  · intro h; exact absurd (mem_univ _) h

theorem applySingle_mul (v : V) (W₁ W₂ : Gate Qubit) (ψ : State V) :
    applySingle v (W₁ * W₂) ψ = applySingle v W₁ (applySingle v W₂ ψ) := by
  funext x
  unfold applySingle
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp [Function.update_idem, mul_assoc]

theorem applySingle_comm {v w : V} (hvw : v ≠ w) (W₁ W₂ : Gate Qubit) (ψ : State V) :
    applySingle v W₁ (applySingle w W₂ ψ) = applySingle w W₂ (applySingle v W₁ ψ) := by
  funext x
  unfold applySingle
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  have h1 : Function.update x v a w = x w := Function.update_of_ne hvw.symm _ _
  have h2 : Function.update x w b v = x v := Function.update_of_ne hvw _ _
  rw [h1, h2, Function.update_comm hvw]
  ring

private lemma update_pair_self (e : V × V) (x : Config V) :
    Function.update (Function.update x e.2 (x e.2)) e.1 (x e.1) = x := by
  funext v
  by_cases h1 : v = e.1
  · subst h1; simp
  · by_cases h2 : v = e.2
    · subst h2; simp [h1]
    · simp [h1, h2]

private lemma update_pair_idem (e : V × V) (x : Config V) (a b : EdgeSpace) :
    Function.update (Function.update
      (Function.update (Function.update x e.2 a.2) e.1 a.1) e.2 b.2) e.1 b.1 =
    Function.update (Function.update x e.2 b.2) e.1 b.1 := by
  funext v
  by_cases h1 : v = e.1
  · subst h1; simp
  · by_cases h2 : v = e.2
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem applyGate_one (e : V × V) (ψ : State V) :
    applyGate e 1 ψ = ψ := by
  funext x
  unfold applyGate
  change ∑ a : EdgeSpace, (1 : Mat EdgeSpace) (x e.1, x e.2) a *
    ψ (Function.update (Function.update x e.2 a.2) e.1 a.1) = ψ x
  rw [Finset.sum_eq_single (x e.1, x e.2)]
  · simp [update_pair_self]
  · intro a _ ha; simp [Matrix.one_apply, Ne.symm ha]
  · intro h; exact absurd (mem_univ _) h

theorem applyGate_mul {e : V × V} (he : e.1 ≠ e.2) (U₁ U₂ : Gate EdgeSpace) (ψ : State V) :
    applyGate e (U₁ * U₂) ψ = applyGate e U₁ (applyGate e U₂ ψ) := by
  funext x
  unfold applyGate
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  have h1 : Function.update (Function.update x e.2 b.2) e.1 b.1 e.1 = b.1 := by simp
  have h2 : Function.update (Function.update x e.2 b.2) e.1 b.1 e.2 = b.2 := by
    rw [Function.update_of_ne he.symm, Function.update_self]
  rw [h1, h2, update_pair_idem, mul_assoc]

/-- Disjoint 2-qubit gates commute on the full `2^n`-dimensional Hilbert space. -/
theorem applyGate_comm {e₁ e₂ : V × V}
    (h11 : e₁.1 ≠ e₂.1) (h12 : e₁.1 ≠ e₂.2) (h21 : e₁.2 ≠ e₂.1) (h22 : e₁.2 ≠ e₂.2)
    (U₁ U₂ : Gate EdgeSpace) (ψ : State V) :
    applyGate e₁ U₁ (applyGate e₂ U₂ ψ) = applyGate e₂ U₂ (applyGate e₁ U₁ ψ) := by
  funext x
  unfold applyGate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  have hu : Function.update (Function.update
      (Function.update (Function.update x e₁.2 a.2) e₁.1 a.1) e₂.2 b.2) e₂.1 b.1 =
    Function.update (Function.update
      (Function.update (Function.update x e₂.2 b.2) e₂.1 b.1) e₁.2 a.2) e₁.1 a.1 := by
    funext v
    by_cases hv1 : v = e₁.1
    · subst hv1; simp [h11, h12]
    · by_cases hv2 : v = e₁.2
      · subst hv2; simp [hv1, h21, h22]
      · by_cases hw1 : v = e₂.1
        · subst hw1; simp [hv1, hv2]
        · by_cases hw2 : v = e₂.2
          · subst hw2; simp [hv1, hv2, hw1]
          · simp [hv1, hv2, hw1, hw2]
  have hx1 : Function.update (Function.update x e₁.2 a.2) e₁.1 a.1 e₂.1 = x e₂.1 := by
    simp [h11.symm, h21.symm]
  have hx2 : Function.update (Function.update x e₁.2 a.2) e₁.1 a.1 e₂.2 = x e₂.2 := by
    simp [h12.symm, h22.symm]
  have hy1 : Function.update (Function.update x e₂.2 b.2) e₂.1 b.1 e₁.1 = x e₁.1 := by
    simp [h11, h12]
  have hy2 : Function.update (Function.update x e₂.2 b.2) e₂.1 b.1 e₁.2 = x e₁.2 := by
    simp [h21, h22]
  rw [hx1, hx2, hy1, hy2, hu]
  ring

/-- A 1-qubit gate on wire `v` commutes with any 2-qubit gate not touching `v`. -/
theorem applySingle_applyGate_comm {v : V} {e : V × V} (hv1 : v ≠ e.1) (hv2 : v ≠ e.2)
    (W : Gate Qubit) (U : Gate EdgeSpace) (ψ : State V) :
    applySingle v W (applyGate e U ψ) = applyGate e U (applySingle v W ψ) := by
  funext x
  unfold applySingle applyGate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  have hu : Function.update (Function.update (Function.update x v a) e.2 b.2) e.1 b.1 =
      Function.update (Function.update (Function.update x e.2 b.2) e.1 b.1) v a := by
    funext w
    by_cases hwv : w = v
    · subst hwv; simp [hv1, hv2]
    · by_cases hw1 : w = e.1
      · subst hw1; simp [hwv]
      · by_cases hw2 : w = e.2
        · subst hw2; simp [hwv, hw1]
        · simp [hwv, hw1, hw2]
  have hx1 : Function.update x v a e.1 = x e.1 := Function.update_of_ne hv1.symm _ _
  have hx2 : Function.update x v a e.2 = x e.2 := Function.update_of_ne hv2.symm _ _
  have hy : Function.update (Function.update x e.2 b.2) e.1 b.1 v = x v := by
    simp [hv1, hv2]
  rw [hx1, hx2, hy, hu]
  ring

/-- Absorbing a 1-qubit gate on `e.1` into the left of a 2-qubit gate on `e`. -/
theorem applySingle_absorb_left {e : V × V} (he : e.1 ≠ e.2)
    (W : Gate Qubit) (U : Gate EdgeSpace) (ψ : State V) :
    applySingle e.1 W (applyGate e U ψ) = applyGate e (liftLeft W * U) ψ := by
  rw [applyGate_mul he]
  funext x
  unfold applySingle applyGate liftLeft
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a₁ _
  rw [Finset.sum_eq_single (x e.2)]
  · simp only [↓reduceIte, mul_one]
    refine congrArg (W.val (x e.1) a₁ * ·) (congrArg (applyGate e U ψ) ?_)
    funext v
    by_cases hv1 : v = e.1
    · subst hv1; simp
    · by_cases hv2 : v = e.2
      · subst hv2; simp [hv1]
      · simp [hv1, hv2]
  · intro a₂ _ ha₂; simp [Ne.symm ha₂]
  · intro h; exact absurd (mem_univ _) h

/-- Absorbing a 1-qubit gate on `e.2` into the left of a 2-qubit gate on `e`. -/
theorem applySingle_absorb_right {e : V × V} (he : e.1 ≠ e.2)
    (W : Gate Qubit) (U : Gate EdgeSpace) (ψ : State V) :
    applySingle e.2 W (applyGate e U ψ) = applyGate e (liftRight W * U) ψ := by
  rw [applyGate_mul he]
  funext x
  unfold applySingle applyGate liftRight
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (x e.1)]
  · apply sum_congr rfl
    intro a₂ _
    simp only [↓reduceIte, one_mul]
    refine congrArg (W.val (x e.2) a₂ * ·) (congrArg (applyGate e U ψ) ?_)
    funext v
    by_cases hv1 : v = e.1
    · subst hv1; simp [he]
    · by_cases hv2 : v = e.2
      · subst hv2; simp [hv1]
      · simp [hv1, hv2]
  · intro a₁ _ ha₁
    apply sum_eq_zero
    intro a₂ _
    simp [Ne.symm ha₁]
  · intro h; exact absurd (mem_univ _) h

/-- Unitarity of single-qubit gates on `State V`. -/
theorem applySingle_inner [Fintype V] (v : V) (W : Gate Qubit) (ψ φ : State V) :
    innerState (applySingle v W ψ) (applySingle v W φ) = innerState ψ φ := by
  unfold innerState applySingle
  let eqv : Config V ≃ (Qubit × ({w : V // w ≠ v} → Qubit)) :=
    { toFun := fun x => (x v, fun w => x w.1)
      invFun := fun p w => if h : w = v then p.1 else p.2 ⟨w, h⟩
      left_inv := fun x => by funext w; by_cases h : w = v <;> simp [h]
      right_inv := fun ⟨q, r⟩ => by
        apply Prod.ext
        · simp
        · funext w; simp [w.2] }
  rw [← Equiv.sum_comp eqv.symm, ← Equiv.sum_comp eqv.symm]
  conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply sum_congr rfl
  intro r _
  have hupd : ∀ q a : Qubit,
      Function.update (eqv.symm (q, r)) v a = eqv.symm (a, r) := by
    intro q a; funext w
    by_cases hw : w = v
    · subst hw; simp [eqv]
    · simp [eqv, hw]
  have hval : ∀ q : Qubit, eqv.symm (q, r) v = q := fun q => by simp [eqv]
  simp_rw [hval, hupd, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ a : Qubit, ∑ b : Qubit,
      (∑ q : Qubit, star (W.val q a) * W.val q b) *
      (star (ψ (eqv.symm (a, r))) * φ (eqv.symm (b, r)))
  · apply sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro q _
    ring
  · have hU : ∀ a b : Qubit,
        (∑ q : Qubit, star (W.val q a) * W.val q b) = (1 : Mat Qubit) a b := by
      intro a b
      have h := congrFun (congrFun (unitary.coe_star_mul_self W) a) b
      simpa [Matrix.mul_apply, Matrix.star_apply] using h
    simp_rw [hU]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
    · intro h; exact absurd (mem_univ _) h

theorem applySingle_normSq [Fintype V] (v : V) (W : Gate Qubit) (ψ : State V) :
    normSqState (applySingle v W ψ) = normSqState ψ := by
  rw [← innerState_self_re, applySingle_inner, innerState_self_re]

/-- Unitarity of two-qubit gates on `State V` (for any proper edge `e.1 ≠ e.2`). -/
theorem applyGate_inner [Fintype V] {e : V × V} (he : e.1 ≠ e.2) (U : Gate EdgeSpace) (ψ φ : State V) :
    innerState (applyGate e U ψ) (applyGate e U φ) = innerState ψ φ := by
  unfold innerState applyGate
  let eqv : Config V ≃ (EdgeSpace × ({w : V // w ≠ e.1 ∧ w ≠ e.2} → Qubit)) :=
    { toFun := fun x => ((x e.1, x e.2), fun w => x w.1)
      invFun := fun p w =>
        if h1 : w = e.1 then p.1.1
        else if h2 : w = e.2 then p.1.2
        else p.2 ⟨w, h1, h2⟩
      left_inv := fun x => by
        funext w
        by_cases h1 : w = e.1
        · subst h1; simp
        · by_cases h2 : w = e.2
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨⟨q1, q2⟩, r⟩ => by
        apply Prod.ext
        · apply Prod.ext <;> simp [he.symm]
        · funext w; simp [w.2.1, w.2.2] }
  rw [← Equiv.sum_comp eqv.symm, ← Equiv.sum_comp eqv.symm]
  conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply sum_congr rfl
  intro r _
  have hupd : ∀ q a : EdgeSpace,
      Function.update (Function.update (eqv.symm (q, r)) e.2 a.2) e.1 a.1 = eqv.symm (a, r) := by
    intro q a; funext w
    by_cases h1 : w = e.1
    · subst h1; simp [eqv]
    · by_cases h2 : w = e.2
      · subst h2; simp [eqv, h1]
      · simp [eqv, h1, h2]
  have hval : ∀ q : EdgeSpace, (eqv.symm (q, r) e.1, eqv.symm (q, r) e.2) = q := by
    intro ⟨q1, q2⟩; exact Prod.ext (by simp [eqv]) (by simp [eqv, he.symm])
  simp_rw [hval, hupd, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ a : EdgeSpace, ∑ b : EdgeSpace,
      (∑ q : EdgeSpace, star (U.val q a) * U.val q b) *
      (star (ψ (eqv.symm (a, r))) * φ (eqv.symm (b, r)))
  · apply sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro q _
    ring
  · have hU : ∀ a b : EdgeSpace,
        (∑ q : EdgeSpace, star (U.val q a) * U.val q b) = (1 : Mat EdgeSpace) a b := by
      intro a b
      have h := congrFun (congrFun (unitary.coe_star_mul_self U) a) b
      simpa [Matrix.mul_apply, Matrix.star_apply] using h
    simp_rw [hU]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
    · intro h; exact absurd (mem_univ _) h

theorem applyGate_normSq [Fintype V] {e : V × V} (he : e.1 ≠ e.2) (U : Gate EdgeSpace) (ψ : State V) :
    normSqState (applyGate e U ψ) = normSqState ψ := by
  rw [← innerState_self_re, applyGate_inner he, innerState_self_re]

/-! ## 3. Full Circuit Evolution and Concrete Born Distribution -/

/-- Sequentially apply a finite list of 2-qubit gates to an initial state `ψ`. -/
def applyGateList (gates : List (V × V × Gate EdgeSpace)) (ψ : State V) : State V :=
  gates.foldl (fun φ g => applyGate (g.1, g.2.1) g.2.2 φ) ψ

theorem applyGateList_normSq [Fintype V] (gates : List (V × V × Gate EdgeSpace))
    (hprop : ∀ g ∈ gates, g.1 ≠ g.2.1) (ψ : State V) :
    normSqState (applyGateList gates ψ) = normSqState ψ := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change normSqState (applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ)) = normSqState ψ
    rw [ih (fun g' hg' => hprop g' (List.mem_cons_of_mem g hg'))]
    exact applyGate_normSq (hprop g List.mem_cons_self) g.2.2 ψ

/-- Pair an edge list with a gate realization `U : Fin edges.length → Gate EdgeSpace`. -/
def zipGates (edges : List (V × V)) (U : Fin edges.length → Gate EdgeSpace) :
    List (V × V × Gate EdgeSpace) :=
  (List.finRange edges.length).map fun k => ((edges.get k).1, (edges.get k).2, U k)

/-- Final quantum state `U |0^n⟩` of the concrete depth-`d` four-matching circuit on `L × L`. -/
def circuitState (L d : ℕ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) : State (Site L) :=
  applyGateList (zipGates (circuitEdges L d) U) (ketZero (Site L))

theorem circuitState_normSq (L d : ℕ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    normSqState (circuitState L d U) = 1 := by
  unfold circuitState
  rw [applyGateList_normSq, ketZero_normSq]
  intro g hg
  simp only [zipGates, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with ⟨k, rfl⟩
  exact (circuitEdges_proper (List.get_mem _ k)).1

/-- Equivalence between `Bool` and `Qubit = Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToQubit (b : Bool) : Qubit := if b then 1 else 0

def qubitToBool (q : Qubit) : Bool := q == 1

def configBoolEquiv (V : Type) : (V → Bool) ≃ Config V where
  toFun x v := boolToQubit (x v)
  invFun q v := qubitToBool (q v)
  left_inv x := by funext v; cases h : x v <;> simp [h, boolToQubit, qubitToBool]
  right_inv q := by
    funext v
    match h : q v with
    | ⟨0, _⟩ => simp [h, qubitToBool, boolToQubit]
    | ⟨1, _⟩ => simp [h, qubitToBool, boolToQubit]

/-- Concrete Born probability distribution `p(x) = |⟨x | ψ⟩|²` on `V → Bool`. -/
def bornProb (ψ : State V) (x : V → Bool) : ℝ :=
  ‖ψ (configBoolEquiv V x)‖ ^ 2

/-- Ideal Born probability distribution `p_U` of the concrete depth-`d` 2D circuit. -/
def circuitBorn (L d : ℕ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) : (Site L → Bool) → ℝ :=
  bornProb (circuitState L d U)

omit [DecidableEq V] in
theorem bornProb_nonneg (ψ : State V) (x : V → Bool) : 0 ≤ bornProb ψ x :=
  sq_nonneg _

theorem bornProb_sum [Fintype V] (ψ : State V) (h : normSqState ψ = 1) :
    ∑ x : V → Bool, bornProb ψ x = 1 :=
  (Equiv.sum_comp (configBoolEquiv V) (fun q : Config V => ‖ψ q‖ ^ 2)).trans h

theorem circuitBorn_nonneg (L d : ℕ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) (x : Site L → Bool) :
    0 ≤ circuitBorn L d U x :=
  bornProb_nonneg _ x

theorem circuitBorn_sum (L d : ℕ)
    (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    ∑ x : Site L → Bool, circuitBorn L d U x = 1 :=
  bornProb_sum _ (circuitState_normSq L d U)

/-- Exact identity connecting `FinalLayer.walsh` on the Born distribution to the
quantum Pauli-`Z` expectation value `⟨ψ | Z_A | ψ⟩`. -/
theorem walsh_bornProb_eq_expectZ [Fintype V] (ψ : State V) (A : Finset V) :
    walsh (bornProb ψ) A = (innerState ψ (applyZ A ψ)).re := by
  unfold walsh bornProb innerState applyZ
  rw [← Equiv.sum_comp (configBoolEquiv V), Complex.re_sum]
  apply sum_congr rfl
  intro x _
  have hchar : character x A = ∏ v ∈ A, if configBoolEquiv V x v = 1 then (-1 : ℝ) else 1 := by
    unfold character signBit configBoolEquiv boolToQubit
    apply prod_congr rfl
    intro v _
    cases h : x v <;> simp [h]
  rw [hchar]
  have hmul : (star (ψ (configBoolEquiv V x)) *
      (((∏ v ∈ A, if configBoolEquiv V x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) *
        ψ (configBoolEquiv V x))).re =
      (∏ v ∈ A, if configBoolEquiv V x v = 1 then (-1 : ℝ) else 1) *
        ‖ψ (configBoolEquiv V x)‖ ^ 2 := by
    have hr : star (ψ (configBoolEquiv V x)) *
        (((∏ v ∈ A, if configBoolEquiv V x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) *
          ψ (configBoolEquiv V x)) =
        (((∏ v ∈ A, if configBoolEquiv V x v = 1 then (-1 : ℝ) else 1 : ℝ) : ℂ) *
          (ψ (configBoolEquiv V x) * star (ψ (configBoolEquiv V x)))) := by ring
    rw [hr, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hmul, mul_comm]

/-- Continuity of `applyGate` with respect to gate and state entries. -/
theorem continuous_applyGate {α : Type*} [TopologicalSpace α] (e : V × V)
    {U : α → Gate EdgeSpace} (hU : Continuous U)
    {ψ : α → State V} (hψ : ∀ x, Continuous (fun a => ψ a x)) :
    ∀ x, Continuous (fun a => applyGate e (U a) (ψ a) x) := by
  intro x
  unfold applyGate
  refine continuous_finset_sum univ fun b _ => ?_
  have hentry : Continuous (fun a => (U a).val (x e.1, x e.2) b) :=
    (continuous_apply b).comp ((continuous_apply (x e.1, x e.2)).comp
      (continuous_subtype_val.comp hU))
  exact hentry.mul (hψ _)

/-- Continuity of the concrete circuit state vector with respect to the gate tuple. -/
theorem continuous_circuitState (L d : ℕ) (x : Config (Site L)) :
    Continuous (fun U : Fin (circuitEdges L d).length → Gate EdgeSpace =>
      circuitState L d U x) := by
  suffices ∀ (ks : List (Fin (circuitEdges L d).length)) (x : Config (Site L)),
      Continuous (fun U : Fin (circuitEdges L d).length → Gate EdgeSpace =>
        applyGateList (ks.map fun k => ((circuitEdges L d).get k |>.1,
          (circuitEdges L d).get k |>.2, U k)) (ketZero (Site L)) x) by
    exact this (List.finRange _) x
  intro ks
  induction ks using List.reverseRecOn with
  | nil =>
    intro x
    simpa [applyGateList] using continuous_const
  | append_singleton ks k ih =>
    intro x
    have hfold : ∀ U : Fin (circuitEdges L d).length → Gate EdgeSpace,
        applyGateList ((ks ++ [k]).map fun j => ((circuitEdges L d).get j |>.1,
          (circuitEdges L d).get j |>.2, U j)) (ketZero (Site L)) x =
        applyGate ((circuitEdges L d).get k) (U k)
          (applyGateList (ks.map fun j => ((circuitEdges L d).get j |>.1,
            (circuitEdges L d).get j |>.2, U j)) (ketZero (Site L))) x := by
      intro U
      simp [applyGateList, List.map_append, List.foldl_append]
    simp_rw [hfold]
    exact continuous_applyGate _ (continuous_apply k) ih x

/-- Continuity of the concrete Born probabilities with respect to the gate tuple. -/
theorem continuous_circuitBorn (L d : ℕ) (x : Site L → Bool) :
    Continuous (fun U : Fin (circuitEdges L d).length → Gate EdgeSpace =>
      circuitBorn L d U x) := by
  unfold circuitBorn bornProb
  exact ((continuous_circuitState L d _).norm).pow 2

/-! ## 4. Commuting Single-Qubit Output Rotations into Last Touching Gates -/

/-- Applying a product of single-qubit unitaries `W : V → Gate Qubit` on a list of sites. -/
def applySingleList (vs : List V) (W : V → Gate Qubit) (ψ : State V) : State V :=
  vs.foldl (fun φ v => applySingle v (W v) φ) ψ

/-- `applySingle` on a site `v` commutes past `applyGateList` when no gate in the list touches `v`. -/
theorem applySingle_applyGateList_comm (gates : List (V × V × Gate EdgeSpace))
    {v : V} (hfree : ∀ g ∈ gates, v ≠ g.1 ∧ v ≠ g.2.1)
    (W : Gate Qubit) (ψ : State V) :
    applySingle v W (applyGateList gates ψ) = applyGateList gates (applySingle v W ψ) := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change applySingle v W (applyGateList gs (applyGate (g.1, g.2.1) g.2.2 ψ)) =
      applyGateList gs (applyGate (g.1, g.2.1) g.2.2 (applySingle v W ψ))
    have hg := hfree g List.mem_cons_self
    rw [ih (fun g' hg' => hfree g' (List.mem_cons_of_mem g hg')),
        applySingle_applyGate_comm hg.1 hg.2]

theorem liftLeft_liftRight_comm (A B : Gate Qubit) :
    liftLeft A * liftRight B = liftRight B * liftLeft A := by
  apply Subtype.ext
  change (A.val ⊗ₖ (1 : Mat Qubit)) * ((1 : Mat Qubit) ⊗ₖ B.val) =
         ((1 : Mat Qubit) ⊗ₖ B.val) * (A.val ⊗ₖ (1 : Mat Qubit))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

/-- The finite set of gate indices touching wire `v`. -/
def touchingIndices (edges : List (V × V)) (v : V) : Finset (Fin edges.length) :=
  univ.filter fun k => (edges.get k).1 = v ∨ (edges.get k).2 = v

/-- The last (maximum) gate index touching wire `v`, given that at least one gate touches `v`. -/
def lastGate (edges : List (V × V)) (v : V)
    (htouch : (touchingIndices edges v).Nonempty) : Fin edges.length :=
  (touchingIndices edges v).max' htouch

theorem lastGate_touches (edges : List (V × V)) (v : V)
    (htouch : (touchingIndices edges v).Nonempty) :
    (edges.get (lastGate edges v htouch)).1 = v ∨
    (edges.get (lastGate edges v htouch)).2 = v :=
  (mem_filter.mp (max'_mem (touchingIndices edges v) htouch)).2

theorem lastGate_is_last (edges : List (V × V)) (v : V)
    (htouch : (touchingIndices edges v).Nonempty)
    {k : Fin edges.length} (hgt : lastGate edges v htouch < k) :
    v ≠ (edges.get k).1 ∧ v ≠ (edges.get k).2 := by
  constructor <;> intro heq
  · have hmem : k ∈ touchingIndices edges v :=
      mem_filter.mpr ⟨mem_univ k, Or.inl heq.symm⟩
    have hle : k ≤ lastGate edges v htouch := le_max' _ k hmem
    exact not_lt_of_ge hle hgt
  · have hmem : k ∈ touchingIndices edges v :=
      mem_filter.mpr ⟨mem_univ k, Or.inr heq.symm⟩
    have hle : k ≤ lastGate edges v htouch := le_max' _ k hmem
    exact not_lt_of_ge hle hgt

/-- Left-multiplication factor on gate `k` absorbing single-qubit output rotations `W : V → Gate Qubit`
at every wire whose last touching gate is `k`. -/
def absorbFactor (edges : List (V × V))
    (htouch : ∀ v : V, (touchingIndices edges v).Nonempty)
    (W : V → Gate Qubit) (k : Fin edges.length) : Gate EdgeSpace :=
  let e := edges.get k
  liftLeft (if lastGate edges e.1 (htouch e.1) = k then W e.1 else 1) *
  liftRight (if lastGate edges e.2 (htouch e.2) = k then W e.2 else 1)

theorem continuous_liftLeft : Continuous liftLeft := by
  change Continuous (fun W : Gate Qubit =>
    (⟨W.val ⊗ₖ (1 : Mat Qubit), (liftLeft W).prop⟩ : Gate EdgeSpace))
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.kroneckerMap_apply]
  have h1 : Continuous (fun W : Gate Qubit => W.val a.1 b.1) :=
    (continuous_apply b.1).comp ((continuous_apply a.1).comp continuous_subtype_val)
  exact h1.mul continuous_const

theorem continuous_liftRight : Continuous liftRight := by
  change Continuous (fun W : Gate Qubit =>
    (⟨(1 : Mat Qubit) ⊗ₖ W.val, (liftRight W).prop⟩ : Gate EdgeSpace))
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.kroneckerMap_apply]
  have h1 : Continuous (fun W : Gate Qubit => W.val a.2 b.2) :=
    (continuous_apply b.2).comp ((continuous_apply a.2).comp continuous_subtype_val)
  exact continuous_const.mul h1

/-- Continuity of `W ↦ absorbFactor edges htouch W` (hence measurability for `leftAction`). -/
theorem continuous_absorbFactor (edges : List (V × V))
    (htouch : ∀ v : V, (touchingIndices edges v).Nonempty) :
    Continuous (absorbFactor edges htouch) := by
  refine continuous_pi fun k => ?_
  unfold absorbFactor
  refine Continuous.mul ?_ ?_
  · split_ifs
    · exact continuous_liftLeft.comp (continuous_apply _)
    · exact continuous_const
  · split_ifs
    · exact continuous_liftRight.comp (continuous_apply _)
    · exact continuous_const

/-- `applySingleList` is invariant under permutations of a duplicate-free list. -/
theorem applySingleList_perm {l₁ l₂ : List V} (hp : l₁.Perm l₂) (hnd : l₁.Nodup)
    (W : V → Gate Qubit) (ψ : State V) :
    applySingleList l₁ W ψ = applySingleList l₂ W ψ := by
  induction hp generalizing ψ with
  | nil => rfl
  | cons x _ ih =>
    simp only [applySingleList, List.foldl_cons]
    exact ih (List.nodup_cons.mp hnd).2 _
  | swap x y l =>
    simp only [applySingleList, List.foldl_cons]
    have hxy : x ≠ y := by
      have h1 := (List.nodup_cons.mp hnd).1
      intro h; subst h; exact h1 List.mem_cons_self
    rw [applySingle_comm hxy.symm]
  | trans hp₁ _ ih₁ ih₂ =>
    rw [ih₁ hnd, ih₂ (hp₁.nodup_iff.mp hnd)]

/-- Global single-qubit output layer `⨂_{v ∈ V} W_v`. -/
def applyAllSingles [Fintype V] (W : V → Gate Qubit) (ψ : State V) : State V :=
  applySingleList Finset.univ.toList W ψ

/-- Explicit matrix-element formula for `applyAllSingles` (independent of `toList` order):
`(⨂_v W_v |ψ⟩)(x) = ∑ a, (∏ v, W_v(x_v, a_v)) ψ(a)`. -/
theorem applyAllSingles_apply [Fintype V] (W : V → Gate Qubit) (ψ : State V) (x : Config V) :
    applyAllSingles W ψ x = ∑ a : Config V, (∏ v : V, (W v).val (x v) (a v)) * ψ a := by
  suffices ∀ (vs : List V) (hnd : vs.Nodup) (ψ : State V) (x : Config V),
      applySingleList vs W ψ x =
      ∑ a : Config V, (∏ v ∈ vs.toFinset, (W v).val (x v) (a v)) *
        (if ∀ v, v ∉ vs → a v = x v then ψ a else 0) by
    have h := this Finset.univ.toList (Finset.nodup_toList _) ψ x
    rw [applyAllSingles, h]
    apply sum_congr rfl
    intro a _
    have hfin : (Finset.univ.toList).toFinset = (Finset.univ : Finset V) := by
      ext v; simp
    have hmem : ∀ v : V, v ∈ Finset.univ.toList := fun v => Finset.mem_toList.mpr (mem_univ v)
    simp [hfin, hmem]
  intro vs
  induction vs with
  | nil =>
    intro _ ψ x
    simp only [applySingleList, List.foldl_nil, List.toFinset_nil, prod_empty, one_mul,
      List.not_mem_nil, not_false_eq_true, forall_true_left]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ hax
      have : ¬ (∀ v, a v = x v) := fun h => hax (funext h)
      simp [this]
    · intro h; exact absurd (mem_univ _) h
  | cons u us ih =>
    intro hnd ψ x
    obtain ⟨hu, hnd_us⟩ := List.nodup_cons.mp hnd
    change applySingleList us W (applySingle u (W u) ψ) x = _
    rw [ih hnd_us (applySingle u (W u) ψ) x]
    have htofin : (u :: us).toFinset = insert u us.toFinset := List.toFinset_cons
    have hu_fin : u ∉ us.toFinset := by simpa using hu
    simp_rw [htofin, prod_insert hu_fin]
    have hlhs : ∀ a : Config V,
        (if ∀ v, v ∉ us → a v = x v then applySingle u (W u) ψ a else 0) =
        ∑ q : Qubit, (if ∀ v, v ∉ us → a v = x v then
          (W u).val (x u) q * ψ (Function.update a u q) else 0) := by
      intro a
      split_ifs with ha
      · unfold applySingle
        rw [ha u hu]
      · simp
    simp_rw [hlhs, Finset.mul_sum]
    rw [Finset.sum_comm]
    let f : Config V → ℂ := fun b =>
      (W u).val (x u) (b u) * (∏ v ∈ us.toFinset, (W v).val (x v) (b v)) *
        if ∀ v, v ∉ u :: us → b v = x v then ψ b else 0
    have hsplit : ∑ b : Config V, f b =
        ∑ q : Qubit, ∑ b ∈ univ.filter (fun c : Config V => c u = q), f b := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : Config V => c u) (fun _ _ => mem_univ _)]
    change _ = ∑ b : Config V, f b
    rw [hsplit]
    apply sum_congr rfl
    intro q _
    rw [← Finset.sum_filter_of_ne (p := fun a : Config V => a u = x u)]
    · refine Finset.sum_bij (fun a _ => Function.update a u q) ?_ ?_ ?_ ?_
      · intro a _
        simp
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : a₁ u = x u := (mem_filter.mp ha₁).2
        have h2 : a₂ u = x u := (mem_filter.mp ha₂).2
        funext v
        by_cases hv : v = u
        · subst hv; rw [h1, h2]
        · have := congrFun heq v
          simpa [hv] using this
      · intro b hb
        refine ⟨Function.update b u (x u), by simp, ?_⟩
        funext v
        by_cases hv : v = u
        · subst hv; simp [(mem_filter.mp hb).2]
        · simp [hv]
      · intro a ha
        have hau : a u = x u := (mem_filter.mp ha).2
        have hprod : ∏ v ∈ us.toFinset, (W v).val (x v) (Function.update a u q v) =
            ∏ v ∈ us.toFinset, (W v).val (x v) (a v) := by
          apply prod_congr rfl
          intro v hv
          have hvu : v ≠ u := fun h => hu_fin (h ▸ hv)
          simp [hvu]
        have hcond : (∀ v, v ∉ us → a v = x v) ↔ (∀ v, v ∉ u :: us → Function.update a u q v = x v) := by
          constructor
          · intro h v hv
            have hvu : v ≠ u := fun h' => hv (by simp [h'])
            have hvus : v ∉ us := fun h' => hv (List.mem_cons_of_mem u h')
            simpa [hvu] using h v hvus
          · intro h v hv
            by_cases hvu : v = u
            · subst hvu; exact hau
            · have hv' : v ∉ u :: us := by simp [hvu, hv]
              simpa [hvu] using h v hv'
        simp only [f, Function.update_self, hprod, hcond]
        split_ifs <;> ring
    · intro a _ hne
      by_contra h
      have hnot : ¬ (∀ v, v ∉ us → a v = x v) := fun ha => h (ha u hu)
      exact hne (by simp [hnot])

/-- Global absorption theorem on any proper gate list covering all wires:
applying single-qubit output rotations `W : V → Gate Qubit` across all wires
equals left-multiplying each gate `k` by `absorbFactor`. -/
theorem absorb_all_singles [Fintype V] (edges : List (V × V))
    (hprop : ∀ e ∈ edges, e.1 ≠ e.2)
    (htouch : ∀ v : V, (touchingIndices edges v).Nonempty)
    (W : V → Gate Qubit) (U : Fin edges.length → Gate EdgeSpace) (ψ : State V) :
    applyAllSingles W (applyGateList (zipGates edges U) ψ) =
    applyGateList (zipGates edges (fun k => absorbFactor edges htouch W k * U k)) ψ := by
  let prefixGates (m : ℕ) (U' : Fin edges.length → Gate EdgeSpace) :
      List (V × V × Gate EdgeSpace) :=
    ((List.finRange edges.length).take m).map fun k => ((edges.get k).1, (edges.get k).2, U' k)
  let doneSites (m : ℕ) : List V :=
    Finset.univ.toList.filter fun v => (lastGate edges v (htouch v)).1 < m
  have hinv : ∀ (m : ℕ) (hm : m ≤ edges.length),
      applySingleList (doneSites m) W (applyGateList (prefixGates m U) ψ) =
      applyGateList (prefixGates m (fun k => absorbFactor edges htouch W k * U k)) ψ := by
    intro m
    induction m with
    | zero =>
      intro _
      have hd : doneSites 0 = [] := by simp [doneSites]
      simp [prefixGates, hd, applySingleList, applyGateList]
    | succ m ih =>
      intro hm
      have hm' : m ≤ edges.length := Nat.le_of_succ_le hm
      let k : Fin edges.length := ⟨m, hm⟩
      let e : V × V := edges.get k
      have he : e.1 ≠ e.2 := hprop e (List.get_mem _ k)
      have htake : (List.finRange edges.length).take (m + 1) =
          (List.finRange edges.length).take m ++ [k] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact hm)]
        simp [k]
      have hpref : ∀ U',
          applyGateList (prefixGates (m + 1) U') ψ =
          applyGate e (U' k) (applyGateList (prefixGates m U') ψ) := by
        intro U'
        simp only [prefixGates, htake, applyGateList, List.map_append, List.map_cons,
          List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, e]
      have hcomm_done : ∀ (vs : List V) (φ : State V),
          (∀ v ∈ vs, (lastGate edges v (htouch v)).1 < m) →
          applySingleList vs W (applyGate e (U k) φ) =
          applyGate e (U k) (applySingleList vs W φ) := by
        intro vs
        induction vs with
        | nil => intro _ _; rfl
        | cons v vs ihv =>
          intro φ hlt
          simp only [applySingleList, List.foldl_cons]
          have hvk : lastGate edges v (htouch v) < k := hlt v List.mem_cons_self
          have hdisj := lastGate_is_last edges v (htouch v) hvk
          rw [applySingle_applyGate_comm hdisj.1 hdisj.2]
          exact ihv _ (fun w hw => hlt w (List.mem_cons_of_mem v hw))
      have hnew_mem : ∀ v : V, (lastGate edges v (htouch v)).1 = m → v = e.1 ∨ v = e.2 := by
        intro v hv
        have heq : lastGate edges v (htouch v) = k := Fin.ext hv
        have ht := lastGate_touches edges v (htouch v)
        rw [heq] at ht
        exact ht.imp Eq.symm Eq.symm
      let s1 : List V := if lastGate edges e.1 (htouch e.1) = k then [e.1] else []
      let s2 : List V := if lastGate edges e.2 (htouch e.2) = k then [e.2] else []
      have hnd_done : (doneSites (m + 1)).Nodup := (Finset.nodup_toList _).filter _
      have hnd_rhs : (doneSites m ++ s1 ++ s2).Nodup := by
        have hnd_m : (doneSites m).Nodup := (Finset.nodup_toList _).filter _
        have h1_not_m : ∀ x ∈ s1, x ∉ doneSites m := by
          intro x hx hmem
          simp only [s1] at hx
          split_ifs at hx with h1
          · simp only [List.mem_singleton] at hx; subst hx
            have hlt : (lastGate edges e.1 (htouch e.1)).1 < m := by
              simpa [doneSites] using hmem
            rw [h1] at hlt; simp [k] at hlt
          · simp at hx
        have h2_not_m : ∀ x ∈ s2, x ∉ doneSites m := by
          intro x hx hmem
          simp only [s2] at hx
          split_ifs at hx with h2
          · simp only [List.mem_singleton] at hx; subst hx
            have hlt : (lastGate edges e.2 (htouch e.2)).1 < m := by
              simpa [doneSites] using hmem
            rw [h2] at hlt; simp [k] at hlt
          · simp at hx
        have h2_not_1 : ∀ x ∈ s2, x ∉ s1 := by
          intro x hx h1
          simp only [s1, s2] at hx h1
          split_ifs at hx h1 <;> simp at hx h1
          subst hx; exact he h1.symm
        have hnd_s1 : s1.Nodup := by unfold s1; split_ifs <;> simp
        have hnd_s2 : s2.Nodup := by unfold s2; split_ifs <;> simp
        have hnd_ms1 : (doneSites m ++ s1).Nodup :=
          List.nodup_append.mpr ⟨hnd_m, hnd_s1, fun a ha hb => h1_not_m a hb ha⟩
        exact List.nodup_append.mpr ⟨hnd_ms1, hnd_s2, fun a ha hb => by
          rcases List.mem_append.mp ha with ha' | ha'
          · exact h2_not_m a hb ha'
          · exact h2_not_1 a hb ha'⟩
      have hperm : (doneSites (m + 1)).Perm (doneSites m ++ s1 ++ s2) := by
        rw [List.perm_ext_iff_of_nodup hnd_done hnd_rhs]
        intro v
        simp only [doneSites, List.mem_filter, Finset.mem_toList, mem_univ, true_and,
          decide_eq_true_eq, List.mem_append, s1, s2]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inl (Or.inl hlt')
          · rcases hnew_mem v heq with rfl | rfl
            · left; right; rw [if_pos (Fin.ext heq)]; simp
            · right; rw [if_pos (Fin.ext heq)]; simp
        · rintro ((hlt | h1) | h2)
          · exact Nat.lt_succ_of_lt hlt
          · split_ifs at h1 with hk1
            · simp only [List.mem_singleton] at h1; subst h1
              rw [hk1]; simp [k]
            · simp at h1
          · split_ifs at h2 with hk2
            · simp only [List.mem_singleton] at h2; subst h2
              rw [hk2]; simp [k]
            · simp at h2
      rw [hpref U, hpref (fun j => absorbFactor edges htouch W j * U j),
          applySingleList_perm hperm hnd_done]
      unfold applySingleList
      rw [List.foldl_append, List.foldl_append]
      change applySingleList s2 W (applySingleList s1 W
        (applySingleList (doneSites m) W (applyGate e (U k) (applyGateList (prefixGates m U) ψ)))) = _
      rw [hcomm_done (doneSites m) _ (fun v hv => by simpa [doneSites] using hv), ih hm']
      have hs1 : ∀ φ, applySingleList s1 W φ =
          applySingle e.1 (if lastGate edges e.1 (htouch e.1) = k then W e.1 else 1) φ := by
        intro φ; unfold s1; split_ifs <;> simp [applySingleList, applySingle_one]
      have hs2 : ∀ φ, applySingleList s2 W φ =
          applySingle e.2 (if lastGate edges e.2 (htouch e.2) = k then W e.2 else 1) φ := by
        intro φ; unfold s2; split_ifs <;> simp [applySingleList, applySingle_one]
      rw [hs1, hs2, applySingle_absorb_left he, applySingle_absorb_right he,
          ← mul_assoc, ← liftLeft_liftRight_comm]
      rfl
  have hfull_sites : doneSites edges.length = Finset.univ.toList := by
    unfold doneSites
    rw [List.filter_eq_self]
    intro v _
    exact decide_eq_true (lastGate edges v (htouch v)).2
  have hfin := hinv edges.length le_rfl
  rw [hfull_sites] at hfin
  have htake_full : (List.finRange edges.length).take edges.length = List.finRange edges.length :=
    List.take_of_length_le (by simp)
  simpa only [applyAllSingles, prefixGates, zipGates, htake_full] using hfin

/-- Concrete wire-touching witness for the depth-`d` four-matching circuit when `L ≥ 2, d ≥ 2`. -/
theorem circuitEdges_touching_nonempty {L d : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d) (v : Site L) :
    (touchingIndices (circuitEdges L d) v).Nonempty := by
  obtain ⟨k, hk⟩ := circuitEdges_wire_touched hL hd v
  exact ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩

/-- Concrete absorption of arbitrary per-site single-qubit output rotations into the
concrete depth-`d` four-matching circuit (`L ≥ 2, d ≥ 2`). -/
theorem circuitState_absorb_singles {L d : ℕ} (hL : 2 ≤ L) (hd : 2 ≤ d)
    (W : Site L → Gate Qubit) (U : Fin (circuitEdges L d).length → Gate EdgeSpace) :
    applyAllSingles W (circuitState L d U) =
    circuitState L d (fun k =>
      absorbFactor (circuitEdges L d) (circuitEdges_touching_nonempty hL hd) W k * U k) :=
  absorb_all_singles (circuitEdges L d) (fun _ he => (circuitEdges_proper he).1)
    (circuitEdges_touching_nonempty hL hd) W U (ketZero (Site L))

end
end Paper.Seeded.Circuit
