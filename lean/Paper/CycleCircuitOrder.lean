import Paper.CycleCircuit

/-!
# Four-cycle permutations, arbitrary ending phase and backward indexing

The forward clock t starts at zero. The backward clock starts at the last
physical matching and continues cyclically after the input. Reversing a
serial gate list reverses the gates within each matching as well.
-/

set_option autoImplicit false
namespace Paper.CycleCircuit
open Finset FinalLayer Paper.Circuit Paper.DepthGeometry

variable {σ : ℕ → Fin 4} {d t : ℕ}

/-- First matching phase p in a prescribed cyclic permutation. -/
def forward (π : Equiv.Perm (Fin 4)) (p : Fin 4) (t : ℕ) : Fin 4 :=
  π (p + standard t)

theorem forward_cyclic (π : Equiv.Perm (Fin 4)) (p : Fin 4) : Cyclic (forward π p) :=
  cyclic_of_perm ((Equiv.addLeft p).trans π)

/-- Choose the first phase so the last actual matching has phase e. -/
def ending (π : Equiv.Perm (Fin 4)) (e : Fin 4) (d : ℕ) :=
  forward π (e - standard (d-1))

theorem ending_cyclic (π : Equiv.Perm (Fin 4)) (e : Fin 4) (d : ℕ) :
    Cyclic (ending π e d) := forward_cyclic _ _

theorem ending_last (π : Equiv.Perm (Fin 4)) (e : Fin 4) (d : ℕ) :
    ending π e d (d-1) = π e := by simp [ending, forward]

theorem ending_layer (π : Equiv.Perm (Fin 4)) (e : Fin 4) (hd : 0 < d) (L : ℕ) :
    (List.range d).map (fun t => matchingEdges L (ending π e d t)) =
      (List.range (d-1)).map (fun t => matchingEdges L (ending π e d t)) ++
        [matchingEdges L (π e)] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [List.range_succ, List.map_append, List.map_singleton, Nat.succ_sub_one]
  rw [show ending π e (n+1) n = π e from ending_last π e (n+1)]

theorem phase_injective (hσ : Cyclic σ) (t : ℕ) {i j : ℕ} (hi : i < 4) (hj : j < 4)
    (he : σ (t+i) = σ (t+j)) : i = j := by
  obtain ⟨π, hπ⟩ := hσ t
  exact congrArg Fin.val (π.injective (((hπ ⟨i,hi⟩).symm.trans he).trans (hπ ⟨j,hj⟩)))

/-- The four-window permutation predicate forces an actual period of four. -/
theorem period_four (hσ : Cyclic σ) (t : ℕ) : σ (t+4) = σ t := by
  obtain ⟨j,hj,hj',_,he⟩ := matching_occurs (t := t) hσ le_rfl (σ (t+4))
  by_cases hh : j = t
  · exact hh ▸ he.symm
  have := phase_injective hσ (t+1) (i := j-(t+1)) (j := 3) (by omega) (by decide)
    (by rw [show t+1+(j-(t+1)) = j by omega, show t+1+3 = t+4 by omega, he])
  omega

theorem phase_mod (hσ : Cyclic σ) (t : ℕ) : σ t = σ (t % 4) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < 4
    · rw [Nat.mod_eq_of_lt ht]
    calc
      _ = σ ((t-4)+4) := by rw [Nat.sub_add_cancel (by omega)]
      _ = σ (t-4) := period_four hσ _
      _ = _ := (ih (t-4) (by omega)).trans (congrArg σ (by omega))

theorem cyclic_representation (hσ : Cyclic σ) :
    ∃ π : Equiv.Perm (Fin 4), σ = forward π 0 := by
  obtain ⟨π,hπ⟩ := hσ 0
  refine ⟨π, funext fun t => ?_⟩
  simpa only [forward, zero_add] using (phase_mod hσ t).trans
    (by simpa only [Nat.zero_add] using hπ (standard t) :
      σ (t%4) = π (standard t))

def reverseAt (σ : ℕ → Fin 4) (d t : ℕ) : Fin 4 :=
  σ ((d+3-t%4)%4)

private def reversal (d : ℕ) : Equiv.Perm (Fin 4) where
  toFun i := standard (d+3-i.val)
  invFun i := standard (d+3-i.val)
  left_inv i := by apply Fin.ext; unfold standard; dsimp; omega
  right_inv i := by apply Fin.ext; unfold standard; dsimp; omega

theorem reverseAt_cyclic (hσ : Cyclic σ) (d : ℕ) : Cyclic (reverseAt σ d) := by
  obtain ⟨π,hπ⟩ := hσ 0
  have he : reverseAt σ d = fun t => ((reversal d).trans π) (standard t) := by
    funext t
    simpa only [Nat.zero_add] using hπ (reversal d (standard t))
  rw [he]
  exact cyclic_of_perm _

theorem reverseAt_eq (hσ : Cyclic σ) (ht : t < d) : reverseAt σ d t = σ (d-1-t) := by
  rw [phase_mod hσ (d-1-t)]
  exact congrArg σ (by omega)

theorem reverseAt_involutive (hσ : Cyclic σ) (d : ℕ) :
    reverseAt (reverseAt σ d) d = σ := by
  funext t
  rw [phase_mod hσ t]
  unfold reverseAt
  exact congrArg σ (by omega)

theorem reverseAt_first (hσ : Cyclic σ) (hd : 0 < d) : reverseAt σ d 0 = σ (d-1) :=
  reverseAt_eq hσ hd

theorem reverse_schedule (hσ : Cyclic σ) (d : ℕ) :
    (List.range d).reverse.map σ = (List.range d).map (reverseAt σ d) := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    have hi : i < d := by simpa using h'
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    exact (reverseAt_eq hσ hi).symm

/-- The two reversals in the Heisenberg gate order are both explicit. -/
theorem edges_reverse (hσ : Cyclic σ) (L d : ℕ) :
    (edges σ L d).reverse =
      (List.range d).flatMap fun t => (matchingEdges L (reverseAt σ d t)).reverse := by
  rw [edges, List.reverse_flatMap]
  have h := congrArg (List.flatMap (fun m => (matchingEdges L m).reverse))
    (reverse_schedule hσ d)
  simpa only [List.flatMap_map, Function.comp_def] using h

end Paper.CycleCircuit
