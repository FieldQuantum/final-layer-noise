import Paper.RouteEstimatesIntegral
import Paper.CycleCircuit
import Paper.SpecialUnitary

/-!
# SM S10. Open rectangular four-matching circuits

Within each layer, enumerate the ordered edges by row-major starting
site. Restricting both endpoints of a square matching removes every
edge crossing the rectangle boundary. Each gate occurrence has its own
coordinate, including repeated edges in successive four-layer cycles.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rectangle

open Finset Paper.Circuit
open Paper.SpecialUnitary (SU4 productHaar)
noncomputable section

variable {r c d : ℕ}

def sites (r c : ℕ) := (List.finRange r).product (List.finRange c)

def matching (r c : ℕ) (m : Fin 4) :=
  ((sites r c).product (sites r c)).filter fun e =>
    decide ((embed e.1,embed e.2) ∈ matchingEdges (max r c) m)

theorem matching_iff (m : Fin 4) (e : Cell r c × Cell r c) :
    e ∈ matching r c m ↔ (embed e.1,embed e.2) ∈ matchingEdges (max r c) m := by
  rcases e with ⟨⟨a,b⟩,⟨e,f⟩⟩
  simp [matching,sites]

theorem matching_nodup (r c : ℕ) (m : Fin 4) : (matching r c m).Nodup := by
  have h : (sites r c).Nodup := (List.nodup_finRange r).product (List.nodup_finRange c)
  exact (h.product h).filter _

theorem separated {m : Fin 4} {a b : Cell r c × Cell r c} (ha : a ∈ matching r c m)
    (hb : b ∈ matching r c m) (hn : a ≠ b) :
    a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
  have h := matchingEdges_disjoint ((matching_iff m a).mp ha) ((matching_iff m b).mp hb)
    (fun he => hn (Prod.ext (embed.injective (congrArg Prod.fst he))
      (embed.injective (congrArg Prod.snd he))))
  exact ⟨fun e => h.1 (congrArg embed e),fun e => h.2.1 (congrArg embed e),
    fun e => h.2.2.1 (congrArg embed e),fun e => h.2.2.2 (congrArg embed e)⟩

def gates (r c d : ℕ) :=
  (List.range d).flatMap fun t => matching r c (CycleCircuit.standard t)

theorem gate_iff (e : Cell r c × Cell r c) :
    e ∈ gates r c d ↔ (embed e.1,embed e.2) ∈ circuitEdges (max r c) d := by
  simp only [gates,circuitEdges,List.mem_flatMap,List.mem_range,matching_iff,
    CycleCircuit.standard]

theorem proper {e : Cell r c × Cell r c} (h : e ∈ gates r c d) :
    e.1 ≠ e.2 ∧ gridDist (embed e.1) (embed e.2) = 1 := by
  have hp := circuitEdges_proper ((gate_iff e).mp h)
  exact ⟨fun he => hp.1 (congrArg embed he),hp.2⟩

theorem cover (hd : 4 ≤ d) (x y : Cell r c) (h : gridDist (embed x) (embed y) = 1) :
    (x,y) ∈ gates r c d ∨ (y,x) ∈ gates r c d := by
  rw [gate_iff,gate_iff]
  obtain ⟨m,hm⟩ := matchingEdges_cover_nn h
  exact hm.imp (CycleCircuit.matching_subset CycleCircuit.standard_cyclic hd m)
    (CycleCircuit.matching_subset CycleCircuit.standard_cyclic hd m)

abbrev Index (r c d : ℕ) := Fin (gates r c d).length
abbrev Ensemble (r c d : ℕ) := Index r c d → SU4

def state (r c d : ℕ) (U : Ensemble r c d) :=
  applyGateList (zipGates (gates r c d) (SpecialUnitary.embed U)) (ketZero (Cell r c))

def born (r c d : ℕ) (U : Ensemble r c d) : Law r c := bornProb (state r c d U)

theorem born_nonneg (U : Ensemble r c d) (x : Cell r c → Bool) :
    0 ≤ born r c d U x := bornProb_nonneg _ _

theorem born_sum (U : Ensemble r c d) : ∑ x, born r c d U x = 1 := by
  apply bornProb_sum
  rw [state,applyGateList_normSq,ketZero_normSq]
  intro g hg
  simp only [zipGates,List.mem_map,List.mem_finRange,true_and] at hg
  obtain ⟨k,rfl⟩ := hg
  exact (proper (List.get_mem _ k)).1

theorem born_measurable (r c d : ℕ) (x : Cell r c → Bool) :
    Measurable (fun U => born r c d U x) := by
  have h := CycleCircuit.gateList_continuous (gates r c d).get (List.finRange _)
    (fun _ => ketZero (Cell r c)) (fun _ => continuous_const) (configBoolEquiv _ x)
  exact (h.norm.pow 2).measurable.comp SpecialUnitary.measurable_embed

end
end Paper.RouteEstimates.Rectangle
