import Paper.Circuit
import Paper.DepthGeometryCycle

/-!
# Physical gate lists for arbitrary matching cycles in S11

The schedule σ runs from input to output. The sites and the four open
boundary matchings are exactly those of the original circuit. Each gate
occurrence, including a repeated physical edge in a later period, has
its own coordinate in the product Haar law.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset FinalLayer Paper.Circuit Paper.DepthGeometry
noncomputable section

/-- Ordered gate occurrences of the forward schedule. -/
def edges (σ : ℕ → Fin 4) (L d : ℕ) : List (Site L × Site L) :=
  (List.range d).flatMap fun t => matchingEdges L (σ t)

abbrev Index (σ : ℕ → Fin 4) (L d : ℕ) := Fin (edges σ L d).length
abbrev Gates (σ : ℕ → Fin 4) (L d : ℕ) := Index σ L d → Gate EdgeSpace

def state (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) : State (Site L) :=
  applyGateList (zipGates (edges σ L d) U) (ketZero (Site L))

def born (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) : (Site L → Bool) → ℝ :=
  bornProb (state σ L d U)

variable {σ : ℕ → Fin 4} {L d : ℕ}

theorem mem_edges {e : Site L × Site L} :
    e ∈ edges σ L d ↔ ∃ t < d, e ∈ matchingEdges L (σ t) := by
  simp only [edges, List.mem_flatMap, List.mem_range]

theorem edges_proper {e : Site L × Site L} (he : e ∈ edges σ L d) :
    e.1 ≠ e.2 ∧ gridDist e.1 e.2 = 1 := by
  obtain ⟨_, _, h⟩ := mem_edges.mp he
  exact matchingEdges_proper h

theorem matching_occurs (hσ : Cyclic σ) {t : ℕ} (ht : t+4 ≤ d) (m : Fin 4) :
    ∃ j, t ≤ j ∧ j < t+4 ∧ j < d ∧ σ j = m := by
  obtain ⟨π, hπ⟩ := hσ t
  refine ⟨t + (π.symm m).val, by omega, by omega, by omega, ?_⟩
  rw [hπ, π.apply_symm_apply]

theorem cover_interval (hσ : Cyclic σ) {t : ℕ} (ht : t+4 ≤ d)
    {x y : Site L} (hxy : gridDist x y = 1) :
    ∃ j, t ≤ j ∧ j < t+4 ∧ j < d ∧
      ((x,y) ∈ matchingEdges L (σ j) ∨ (y,x) ∈ matchingEdges L (σ j)) := by
  obtain ⟨m, hm⟩ := matchingEdges_cover_nn hxy
  obtain ⟨j, hj, hj', hjd, he⟩ := matching_occurs hσ ht m
  exact ⟨j, hj, hj', hjd, by rw [he]; exact hm⟩

theorem matching_subset (hσ : Cyclic σ) (hd : 4 ≤ d) (m : Fin 4)
    {e : Site L × Site L} (he : e ∈ matchingEdges L m) : e ∈ edges σ L d := by
  obtain ⟨j, _, _, hj, h⟩ := matching_occurs (t := 0) hσ hd m
  exact mem_edges.mpr ⟨j, hj, h.symm ▸ he⟩

theorem edges_wire_touched (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (x : Site L) :
    ∃ k : Index σ L d, ((edges σ L d).get k).1 = x ∨ ((edges σ L d).get k).2 = x := by
  obtain ⟨k, hk⟩ := circuitEdges_wire_touched hL (le_refl 2) x
  have hm := List.get_mem (circuitEdges L 2) k
  simp only [circuitEdges, List.mem_flatMap, List.mem_range] at hm
  obtain ⟨t, _, h⟩ := hm
  obtain ⟨j, he⟩ := List.mem_iff_get.mp (matching_subset hσ hd _ h)
  exact ⟨j, by rw [he]; exact hk⟩

theorem edges_touching_nonempty (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d) (v : Site L) :
    (touchingIndices (edges σ L d) v).Nonempty := by
  obtain ⟨k, hk⟩ := edges_wire_touched hσ hL hd v
  exact ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩

theorem state_absorb_singles (hσ : Cyclic σ) (hL : 2 ≤ L) (hd : 4 ≤ d)
    (W : Site L → Gate Qubit) (U : Gates σ L d) :
    applyAllSingles W (state σ L d U) =
      state σ L d (fun k => absorbFactor (edges σ L d)
        (edges_touching_nonempty hσ hL hd) W k * U k) :=
  absorb_all_singles _ (fun _ he => (edges_proper he).1)
    (edges_touching_nonempty hσ hL hd) W U _

theorem state_normalized (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) :
    normSqState (state σ L d U) = 1 := by
  unfold state
  rw [applyGateList_normSq, ketZero_normSq]
  intro g hg
  simp only [zipGates, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨k, rfl⟩ := hg
  exact (edges_proper (List.get_mem _ k)).1

theorem born_apply (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) (x : Site L → Bool) :
    born σ L d U x = ‖state σ L d U (configBoolEquiv (Site L) x)‖^2 := rfl

theorem born_nonneg (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) (x : Site L → Bool) :
    0 ≤ born σ L d U x := bornProb_nonneg _ _

theorem born_sum (σ : ℕ → Fin 4) (L d : ℕ) (U : Gates σ L d) :
    ∑ x, born σ L d U x = 1 := bornProb_sum _ (state_normalized σ L d U)

theorem gateList_continuous {V ι : Type} [DecidableEq V]
    (e : ι → V × V) (ks : List ι) (ψ : (ι → Gate EdgeSpace) → State V)
    (hψ : ∀ x, Continuous (fun U => ψ U x)) :
    ∀ x, Continuous (fun U : ι → Gate EdgeSpace =>
      applyGateList (ks.map fun k => ((e k).1, (e k).2, U k)) (ψ U) x) := by
  induction ks generalizing ψ with
  | nil => exact hψ
  | cons k ks ih => exact ih _ (continuous_applyGate (e k) (continuous_apply k) hψ)

theorem state_continuous (σ : ℕ → Fin 4) (L d : ℕ) (x : Config (Site L)) :
    Continuous (fun U : Gates σ L d => state σ L d U x) :=
  gateList_continuous (edges σ L d).get (List.finRange _) (fun _ => ketZero (Site L))
    (fun _ => continuous_const) x

theorem born_continuous (σ : ℕ → Fin 4) (L d : ℕ) (x : Site L → Bool) :
    Continuous (fun U : Gates σ L d => born σ L d U x) :=
  ((state_continuous σ L d (configBoolEquiv (Site L) x)).norm).pow 2

/-- The previous circuit model is the identity permutation at phase zero. -/
def standard (t : ℕ) : Fin 4 := ⟨t % 4, Nat.mod_lt t (by decide)⟩

theorem standard_cyclic : Cyclic standard := cyclic_of_perm (Equiv.refl _)

theorem standard_edges (L d : ℕ) : edges standard L d = circuitEdges L d := rfl

theorem standard_born (L d : ℕ) (U : Gates standard L d) :
    born standard L d U = circuitBorn L d U := rfl

end
end Paper.CycleCircuit
