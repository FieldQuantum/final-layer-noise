import Paper.ProtocolWeightPhase

/-!
# SM S9. A common invisible set for every requested depth

Every shorter prefix of a trajectory in H is exactly the corresponding
clear circuit. At full depth the state can differ by a terminal list of
Z operations. Both facts use the same 2d+1 cut through the layer list.
-/

set_option autoImplicit false
namespace Paper.ProtocolWeight.Device

open Finset Paper.Circuit Paper.Empirical.Patch Paper.Empirical.Conditional
open Paper.RouteEstimates Paper.RouteEstimates.Sycamore
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {V : Type} [Fintype V] [DecidableEq V]
  (M : Device A) (G : Schedule A M.layer V)

def arranged (x : ∀ i, A i) (t : Fin 81) :=
  G t (fun i => x i)

def beforeLast (x : ∀ i, A i) := List.ofFn fun t : Fin (2*M.depth.val) =>
  M.arranged G x (layerIndex M.depth t.castSucc)

omit [DecidableEq I] [∀ i, DecidableEq (A i)] [Fintype V] [DecidableEq V] in
theorem split_last (x : ∀ i, A i) :
    layers G M.depth (portion (through M.layer M.depth) x) =
      M.beforeLast G x ++ [M.arranged G x M.finalIndex] := by
  rw [layers,List.ofFn_succ',List.concat_eq_append]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem before_clear {x : ∀ i, A i} (hx : x ∈ M.H) :
    M.beforeLast G x = M.beforeLast G M.z := by
  unfold beforeLast
  refine congrArg List.ofFn (funext fun t => ?_)
  unfold arranged
  refine congrArg (G _) (funext fun i => ?_)
  apply M.earlier hx
  rw [(mem_filter.mp i.property).2]
  exact t.isLt

omit [Fintype V] [DecidableEq V] in
theorem append_Z (hG : M.TerminalZ G) {x : ∀ i, A i} (hx : x ∈ M.H) :
    ∃ zs, OnlyZ zs ∧
      (layers G M.depth (portion (through M.layer M.depth) x)).flatten =
        (layers G M.depth (portion (through M.layer M.depth) M.z)).flatten ++ zs := by
  have h (i : ↥(locations M.layer M.finalIndex)) : x i ∈ M.phase i := by
    apply M.terminal hx
    rw [(mem_filter.mp i.property).2]
    rfl
  obtain ⟨zs,hz,he⟩ := hG (fun i => x i) h
  refine ⟨zs,hz,?_⟩
  rw [M.split_last G x,M.split_last G M.z,M.before_clear G hx]
  simp [arranged,he,List.append_assoc]

theorem invisible (hG : M.TerminalZ G) {d : Fin 41} (hd : d ≤ M.depth)
    {x : ∀ i, A i} (hx : x ∈ M.H) :
    born G d (portion (through M.layer d) x) = born G d (portion (through M.layer d) M.z) := by
  rcases hd.eq_or_lt with rfl | hl
  · obtain ⟨zs,hz,he⟩ := M.append_Z G hG hx
    unfold born state
    rw [he,List.foldl_append,z_born _ hz]
  · rw [M.clean_prefix hx hl]

theorem collapse_born (hG : M.TerminalZ G) {d : Fin 41} (hd : d ≤ M.depth)
    (x : ∀ i, A i) :
    born G d (portion (through M.layer d) (M.plan.collapse x)) =
      born G d (portion (through M.layer d) x) := by
  change born G d (portion (through M.layer d) (if x ∈ M.H then M.z else x)) = _
  split
  · rename_i hx
    exact (M.invisible G hG hd hx).symm
  · rfl

end
end Paper.ProtocolWeight.Device
