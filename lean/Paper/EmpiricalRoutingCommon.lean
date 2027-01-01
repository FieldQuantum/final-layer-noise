import Paper.EmpiricalRoutingCone

/-!
# SM S10. An exact common matching subcircuit for a physical row

The subcircuit is independent of the bit being queried, its proposed
value, all measurement records and the deletion mask. It retains the
original order, layer number and gate value at every selected occurrence.
-/

set_option autoImplicit false
namespace Paper.Empirical.Cuts.Routing

open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.CycleCircuit
open Paper.Strip (Layer)
open Paper.Sampler Paper.TensorChain Paper.ReviewIterate
open Paper.FinitePrecision (joint)
noncomputable section

variable {L d : ℕ}

def target (w : ℕ) (r : Fin L) :=
  insert (r,Paper.ReviewIterate.Row.last r) (retainedWindow univ w (r,Paper.ReviewIterate.Row.last r))

variable (U : Gates standard L d) (T : Finset (Site L)) (w : ℕ) (r : Fin L)
  (x : Site L → Bool)

def circuit : List (Layer L) :=
  (tight (target w r) (layers standard L d U).reverse).reverse

theorem circuit_length : (circuit U w r).length = d := by
  rw [circuit,List.length_reverse,tight_length,List.length_reverse,layers_length]

def common : Exact.Physical L d :=
  fun t => (circuit U w r).get (Fin.cast (circuit_length U w r).symm t)

theorem common_layers : List.ofFn (common U w r) = circuit U w r := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,circuit_length]
  · intro i hi hi'
    simp [common]

theorem common_sub (t : Fin d) : ∃ k ∈ layers standard L d U, (common U w r t).Sublist k := by
  have h : common U w r t ∈ (tight (target w r) (layers standard L d U).reverse) :=
    List.mem_reverse.mp (List.get_mem _ _)
  obtain ⟨k,hk,hsub⟩ := tight_sub _ _ h
  exact ⟨k,List.mem_reverse.mp hk,hsub⟩

theorem common_matching (t : Fin d) : TensorCost.Matching (Exact.layout (common U w r) t) := by
  obtain ⟨k,hk,hs⟩ := common_sub U w r t
  constructor
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    exact ((layers_valid standard L d U k hk).1 a (hs.subset ha)).1
  · rw [Exact.layout,List.pairwise_map]
    exact (layer_disjoint hk).sublist hs

theorem common_support (t : Fin d) (g : IntegerQuery.WordGate L)
    (hg : g ∈ Exact.layout (common U w r) t) :
    gridDist g.1 g.2.1 ≤ 1 ∧ inside w d (r,Paper.ReviewIterate.Row.last r) g.1.1 ∧
      inside w d (r,Paper.ReviewIterate.Row.last r) g.2.1.1 := by
  obtain ⟨k,hk,hs⟩ := common_sub U w r t
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  have him : common U w r t ∈ tight (target w r) (layers standard L d U).reverse :=
    List.mem_reverse.mp (List.get_mem _ _)
  have he := tight_ball (target w r) (layers standard L d U).reverse
    (fun l hl => layers_valid _ _ _ _ l (List.mem_reverse.mp hl)) a
    (List.mem_flatten.mpr ⟨_,him,ha⟩)
  rw [List.length_reverse,layers_length] at he
  have ht : target w r = insert (r,Paper.ReviewIterate.Row.last r) (windowOf w (r,Paper.ReviewIterate.Row.last r)) := by
    rw [target,retainedWindow,univ_inter]
  rw [ht] at he
  exact ⟨((layers_valid standard L d U k hk).1 a (hs.subset ha)).2.le,
    inside_of_ball he.1,inside_of_ball he.2⟩

theorem joint_common (j : Fin L) (s : Bool) :
    joint (born standard L d U) (retainedWindow T w (r,j)) (r,j) x s =
      joint (bornProb (applyGateList (List.ofFn (common U w r)).flatten (ketZero (Site L))))
        (retainedWindow T w (r,j)) (r,j) x s := by
  have ho : SupportedOn (target w r) (Strip.event (retainedWindow T w (r,j)) (r,j) x s) := by
    intro e W ψ h₁ h₂
    exact Strip.event_supported _ _ _ _ e W ψ
      (fun h => h₁ (Row.window_subset T w r j h)) (fun h => h₂ (Row.window_subset T w r j h))
  have he := tight_expectation (layers standard L d U).reverse
    (fun l hl => layers_valid _ _ _ _ l (List.mem_reverse.mp hl)) _ _ ho (ketZero (Site L))
  rw [List.reverse_reverse,apply_layers,applyLayers_flatten] at he
  rw [common_layers,born,Strip.joint_eq_inner,Strip.joint_eq_inner]
  exact congrArg Complex.re he

end
end Paper.Empirical.Cuts.Routing
