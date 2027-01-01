import Paper.SquareFarProduct

/-!
# S1, sitewise symmetry and the Boolean Fourier criterion for uniformity

A terminal bit flip at a touched site can be absorbed into a fixed
left translation of the last gate at that site. No coverage hypothesis
is needed for other sites.
-/
set_option autoImplicit false

namespace Paper.SquareFar
open Finset FinalLayer Paper.Circuit Paper.ChannelsConcrete
noncomputable section

variable {V κ : Type} [DecidableEq V]

def tagged (e : κ → V × V) (U : κ → Gate EdgeSpace) (k : κ) :=
  ((e k).1, (e k).2, U k)

private theorem absorb_touched_list (e : κ → V × V) (hp : ∀ k, (e k).1 ≠ (e k).2)
    (i : V) (B : Gate Qubit) (ks : List κ) (hn : ks.Nodup)
    (ht : ∃ k ∈ ks, (e k).1 = i ∨ (e k).2 = i) :
    ∃ A : κ → Gate EdgeSpace, (∀ k ∉ ks, A k = 1) ∧
      ∀ (U : κ → Gate EdgeSpace) (ψ : State V),
        applySingle i B (applyGateList (ks.map (tagged e U)) ψ) =
        applyGateList (ks.map (tagged e (A * U))) ψ := by
  classical
  induction ks with
  | nil => simp at ht
  | cons k ks ih =>
    obtain ⟨hk,hns⟩ := List.nodup_cons.mp hn
    by_cases hh : ∃ j ∈ ks, (e j).1 = i ∨ (e j).2 = i
    · obtain ⟨A,hA,he⟩ := ih hns hh
      refine ⟨A,fun j hj => hA j (fun h => hj (List.mem_cons_of_mem _ h)),?_⟩
      intro U ψ
      change applySingle i B (applyGateList (ks.map (tagged e U)) (applyGate (e k) (U k) ψ)) =
        applyGateList (ks.map (tagged e (A * U))) (applyGate (e k) ((A * U) k) ψ)
      rw [he, Pi.mul_apply, hA k hk, one_mul]
    · have hki : (e k).1 = i ∨ (e k).2 = i := by
        obtain ⟨j,hj,hj'⟩ := ht
        rcases List.mem_cons.mp hj with rfl | hm
        · exact hj'
        · exact (hh ⟨j,hm,hj'⟩).elim
      let W := if (e k).1 = i then liftLeft B else liftRight B
      let A : κ → Gate EdgeSpace := fun j => if j = k then W else 1
      have hgate (U : κ → Gate EdgeSpace) (ψ : State V) :
          applySingle i B (applyGate (e k) (U k) ψ) =
          applyGate (e k) ((A * U) k) ψ := by
        simp only [Pi.mul_apply, A, if_true, W]
        split
        · rename_i h
          rw [← h]
          exact applySingle_absorb_left (hp k) B _ _
        · rename_i h
          rw [← hki.resolve_left h]
          exact applySingle_absorb_right (hp k) B _ _
      refine ⟨A,?_,?_⟩
      · intro j hj
        exact if_neg (fun h => hj (List.mem_cons.mpr (Or.inl h)))
      intro U ψ
      have he : ks.map (tagged e (A * U)) = ks.map (tagged e U) := by
        apply List.map_congr_left
        intro j hj
        have hne : j ≠ k := fun h => hk (h ▸ hj)
        simp [tagged, A, hne]
      have hfree : ∀ g ∈ ks.map (tagged e U), i ≠ g.1 ∧ i ≠ g.2.1 := by
        intro g hg
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
        exact ⟨fun h => hh ⟨j,hj,Or.inl h.symm⟩, fun h => hh ⟨j,hj,Or.inr h.symm⟩⟩
      change applySingle i B (applyGateList (ks.map (tagged e U)) (applyGate (e k) (U k) ψ)) =
        applyGateList (ks.map (tagged e (A * U))) (applyGate (e k) ((A * U) k) ψ)
      rw [applySingle_applyGateList_comm _ hfree, hgate, he]

theorem absorb_touched (es : List (V × V)) (hp : ∀ e ∈ es, e.1 ≠ e.2)
    {i : V} (h : (touchingIndices es i).Nonempty) (B : Gate Qubit) :
    ∃ A : Fin es.length → Gate EdgeSpace, ∀ (U : Fin es.length → Gate EdgeSpace) (ψ : State V),
      applySingle i B (applyGateList (zipGates es U) ψ) =
        applyGateList (zipGates es (A * U)) ψ := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨A, _, hA⟩ := absorb_touched_list es.get (fun j => hp _ (List.get_mem es j)) i B
    (List.finRange _) (List.nodup_finRange _) ⟨k,List.mem_finRange k,(mem_filter.mp hk).2⟩
  exact ⟨A, hA⟩

theorem born_flip (i : V) (ψ : State V) (x : V → Bool) :
    bornProb (applySingle i pauliXGate ψ) x = bornProb ψ (invertBit x i) := by
  have he : configBoolEquiv V (invertBit x i) =
      Function.update (configBoolEquiv V x) i (boolToQubit (!x i)) := by
    funext j
    by_cases h : j = i
    · subst j; simp [configBoolEquiv, invertBit]
    · simp [configBoolEquiv, invertBit, h]
  rw [bornProb, bornProb, he, applySingle, Fin.sum_univ_two]
  cases hx : x i <;> simp [pauliXGate, pauli, configBoolEquiv, boolToQubit, hx]

variable [Fintype V]

theorem flip_walsh_zero {i : V} {p : (V → Bool) → ℝ}
    (h : ∀ x, p (invertBit x i) = p x)
    {S : Finset V} (hi : i ∈ S) : walsh p S = 0 := by
  have hinv : Function.Involutive (fun x : V → Bool => invertBit x i) := by
    intro x
    funext j
    by_cases hj : j = i
    · subst j; simp [invertBit]
    · simp [invertBit, hj]
  let e := hinv.toPerm
  have he := Equiv.sum_comp e (fun x => p x * character x S)
  change (∑ x, p (invertBit x i) * character (invertBit x i) S) = walsh p S at he
  simp_rw [h, character_flip, walshSign, if_pos hi, ← mul_assoc, ← sum_mul] at he
  unfold walsh at he ⊢
  linarith

theorem uniform_of_walsh {p : (V → Bool) → ℝ} (hs : ∑ x, p x = 1)
    (hw : ∀ S : Finset V, S.Nonempty → walsh p S = 0) :
    p = uniform V := by
  funext x
  have h := walsh_invert p x
  rw [sum_eq_single (∅ : Finset V)] at h
  · have he : signedWalsh p x ∅ = 1 := by simp [signedWalsh, walsh, character, hs]
    rw [he] at h
    rw [uniform, div_pow, one_pow, eq_div_iff (by positivity), mul_comm]
    exact h.symm
  · intro S _ hn
    rw [signedWalsh, hw S (nonempty_iff_ne_empty.mpr hn), zero_mul]
  · exact fun h => (h (mem_univ _)).elim

end
end Paper.SquareFar
