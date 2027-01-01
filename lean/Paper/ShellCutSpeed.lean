import Paper.ShellCutConditional

/-!
# Speed of a descendant in the serialized Heisenberg list

Each nontrivial backward cone step can be read as a forward path
segment. The next step sharing its intermediate wire must be in a
strictly later physical layer. This controls each coordinate using the
actual matching counts, even when some layers are empty.
-/

set_option autoImplicit false
namespace Paper.ShellCut

open Finset FinalLayer Paper.Circuit Paper.CycleCircuit Paper.LocalGeometry
open Paper.DepthGeometry
open scoped Classical
noncomputable section

namespace Cut
variable {σ : ℕ → Fin 4} {L d : ℕ} (C : Cut σ L d)

def revIndex (j : ℕ) (hj : j < C.indices.length) : Index σ L d :=
  C.indices.get ⟨C.indices.length - 1 - j, by omega⟩

theorem rev_retained (j : ℕ) (hj : j < C.indices.length) :
    C.revIndex j hj ∈ C.retained := C.index_mem.mp (List.get_mem _ _)

theorem rev_lt {i j : ℕ} (hi : i < C.indices.length) (hj : j < C.indices.length) (h : i < j) :
    C.revIndex j hj < C.revIndex i hi := by
  have hpw : C.indices.Pairwise (· < ·) := by
    exact List.Pairwise.filter _ (by
      rw [List.pairwise_iff_getElem]
      intro a b _ _ hab
      simpa using hab)
  exact List.pairwise_iff_getElem.mp hpw (C.indices.length - 1 - j)
    (C.indices.length - 1 - i) (by omega) (by omega) (by omega)

theorem adjacent {k : Index σ L d} {x y : Site L}
    (hx : incident σ L d k x) (hy : incident σ L d k y)
    {t : ℕ} (ht : t ≤ layerOf σ L d k) :
    FwdPath σ L d t x (layerOf σ L d k + 1) y := by
  have hs : FwdPath σ L d t x (layerOf σ L d k) x := fwdPath_stay_le ht _
  have hm := (layerOf_spec σ L d k).2
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact .stay hs
  · exact .cross hs (Or.inl hm)
  · exact .cross hs (Or.inr hm)
  · exact .stay hs

variable (h : Nonempty C.Wire)

theorem cone_path (x : C.Wire) (n : ℕ) (hn : n ≤ C.indices.length)
    (y : C.Wire) (hy : y ∈ cone (fun j => {C.edge h j}) {x} n)
    (t : ℕ) (ht : t ≤ d)
    (hs : ∀ i (hi : i < n), incident σ L d (C.revIndex i (hi.trans_le hn)) y.1 →
      t ≤ layerOf σ L d (C.revIndex i (hi.trans_le hn))) :
    FwdPath σ L d t y.1 d x.1 := by
  induction n generalizing y t with
  | zero =>
    have hyx : y = x := hy
    subst y
    exact fwdPath_stay_le ht _
  | succ n ih =>
    have hn' : n < C.indices.length := hn
    obtain ⟨z,hz,hzy⟩ := hy
    by_cases he : z = y
    · subst z
      exact ih hn'.le y hz t ht (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    let k := C.revIndex n hn'
    have hint : incident σ L d k z.1 ∧ incident σ L d k y.1 := by
      obtain ⟨h₁,h₂⟩ := C.edge_val h n hn'
      rcases hzy with h'|h'|h'
      · exact (he h').elim
      · have hh := mem_singleton.mp h'
        exact ⟨Or.inl ((congrArg (fun a : C.Wire × C.Wire => a.1.1) hh).trans h₁),
          Or.inr ((congrArg (fun a : C.Wire × C.Wire => a.2.1) hh).trans h₂)⟩
      · have hh := mem_singleton.mp h'
        exact ⟨Or.inr ((congrArg (fun a : C.Wire × C.Wire => a.2.1) hh).trans h₂),
          Or.inl ((congrArg (fun a : C.Wire × C.Wire => a.1.1) hh).trans h₁)⟩
    refine fwdPath_trans (adjacent hint.2 hint.1 (hs n (Nat.lt_succ_self n) hint.2))
      (ih hn'.le z hz _ (layerOf_spec σ L d k).1 ?_)
    exact fun i hi hzi =>
      incident_later (C.rev_lt (hi.trans hn') hn' hi) hint.1 hzi

theorem cone_speed (hσ : Cyclic σ) (x y : C.Wire)
    (hy : y ∈ cone (fun j => {C.edge h j}) {x} C.activeList.length) (b : Bool) :
    Nat.dist (coord b (C.point x)) (coord b (C.point y)) ≤ d / 2 + 1 := by
  have hp := C.cone_path h x _ C.active_length.le y hy 0 (Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
  exact ((pathReach hp).symm b).trans (hσ.remaining_bound _ _ _)
end Cut

end
end Paper.ShellCut
