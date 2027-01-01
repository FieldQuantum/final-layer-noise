import Paper.RouteEstimatesSycamore

/-!
# SM S9. Reusing the physical state of a prefix

A layer is a list of one- and two-qubit unitary instructions, including
any Pauli instructions selected by that layer's fault symbols. A prefix
takes exactly 2d+1 layers of the same schedule. Continuing the stored
state with the remaining layers gives the output state at a later depth.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Sycamore

open Finset Paper.ObservableMean Paper.Empirical Paper.Empirical.Conditional
open Paper.Empirical.Patch Paper.Circuit
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {layer : I → Fin 81} {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}

def locations (layer : I → Fin 81) (t : Fin 81) :=
  univ.filter fun i => layer i = t

abbrev Schedule (A : I → Type) (layer : I → Fin 81) (V : Type) :=
  ∀ t, (∀ i : ↥(locations layer t), A i) → List (Local V)

def layerIndex (d : Fin 41) (t : Fin (2*d.val+1)) : Fin 81 := ⟨t.val,by omega⟩

omit [DecidableEq I] in
theorem included (d : Fin 41) (t : Fin (2*d.val+1)) :
    locations layer (layerIndex d t) ⊆ through layer d := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [(mem_filter.mp hi).2]
  exact t.isLt

def layers (G : Schedule A layer V) (d : Fin 41)
    (u : ∀ i : ↥(through layer d), A i) : List (List (Local V)) :=
  List.ofFn fun t : Fin (2*d.val+1) =>
    G (layerIndex d t) (fun i => u ⟨i,included d t i.property⟩)

def state (G : Schedule A layer V) (d : Fin 41) (u : ∀ i : ↥(through layer d), A i) :=
  (layers G d u).flatten.foldl action (ketZero V)

def born (G : Schedule A layer V) : Laws A layer V :=
  fun d u => bornProb (state G d u)

omit [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [Fintype V] [DecidableEq V] in
theorem layers_prefix (G : Schedule A layer V) {d e : Fin 41} (h : d ≤ e) (x : ∀ i, A i) :
    (layers G e (portion (through layer e) x)).take (2*d.val+1) =
      layers G d (portion (through layer d) x) := by
  apply List.ext_getElem
  · simp only [layers,List.length_take,List.length_ofFn]
    omega
  · intro j hj hj'
    rw [List.getElem_take]
    simp only [layers,List.getElem_ofFn]
    rfl

omit [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem continue_state (G : Schedule A layer V) {d e : Fin 41} (h : d ≤ e)
    (x : ∀ i, A i) :
    state G e (portion (through layer e) x) =
      ((layers G e (portion (through layer e) x)).drop (2*d.val+1)).flatten.foldl action
        (state G d (portion (through layer d) x)) := by
  unfold state
  rw [← layers_prefix G h x,← List.foldl_append,← List.flatten_append,
    List.take_append_drop]

omit [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem born_sum (G : Schedule A layer V) (d : Fin 41)
    (u : ∀ i : ↥(through layer d), A i) : ∑ y, born G d u y = 1 := by
  apply bornProb_sum
  rw [state,local_norm,ketZero_normSq]

/-- For the calibrated computational-basis sampler, both ways of
sampling the output batches have the same exact prefix expectation. -/
theorem patch_expectation {w : ∀ i, A i → ℝ} {z : ∀ i, A i}
    (hw : ∀ i x, 0 ≤ w i x) (sw : ∀ i, ∑ x, w i x = 1) (hz : product w z < 1)
    (G : Schedule A layer V) (e : V ↪ Site L) {m : Fin 41 → ℕ} (d : Fin 41)
    (hm : 0 < m d) :
    let P := born G
    mean (paths (product w) z m (realized P e))
        (fourXEB (product w) z m d (ideal P z d)) = target w z P e d ∧
    mean (replayLaw (product w) z m (realized P e))
      (fun r => xeb (Fintype.card V) (ideal P z d) (r.2 d)) = target w z P e d :=
  expectation hw sw hz (fun _ _ => bornProb_nonneg _) (born_sum G) e d hm

end
end Paper.RouteEstimates.Sycamore
