import Paper.AllToAllHistory

/-!
# SM S8. The conditional matching law after an exposed history

A fixed history records disjoint edges revealed from the initially
smaller side H. Each choice of an unmatched site may depend on the
previous answers. For a prescribed sequence of such choices and answers,
the compatible matchings are exactly the completions of those edges.

Deleting the exposed edges gives a bijection from this conditioning event
to the perfect matchings on the remaining register. The law is proved for
every test of the residual matching before specializing to a crossing.
-/
set_option autoImplicit false

namespace Paper.ReleaseMixing
open Finset Paper.AllToAll
noncomputable section

variable {V : Type} [LinearOrder V]

/-- j exposed edges starting from W and leaving R unmatched. The choices
are unconstrained within the unmatched portion of H. -/
inductive Exposure (H : Finset V) : ℕ → Finset V → Finset V → Finset (V × V) → Prop
  | nil (W : Finset V) : Exposure H 0 W W ∅
  | cons {j : ℕ} {W R : Finset V} {P : Finset (V × V)} {x y : V}
      (hx : x ∈ W ∩ H) (hy : y ∈ W.erase x) (tail : Exposure H j (rest W x y) R P) :
      Exposure H (j+1) W R (insert (edge x y) P)

variable {H W R : Finset V} {P M N : Finset (V × V)} {j : ℕ}

/-- Adding a prescribed exposure to a residual matching always gives a
completion. The disjointness assertion is also the right inverse law. -/
private theorem attach (h : Exposure H j W R P) (hn : Perfect R N) :
    Perfect W (P ∪ N) ∧ Disjoint P N := by
  induction h with
  | nil => simpa using hn
  | @cons j W R P x y hx hy _ ih =>
    obtain ⟨hm,hd⟩ := ih hn
    rw [insert_union]
    refine ⟨hm.insert (mem_inter.mp hx).1 hy, disjoint_left.mpr ?_⟩
    intro e he he'
    rcases mem_insert.mp he with rfl | he
    · exact hm.no_new_edge (mem_union_right _ he')
    · exact disjoint_left.mp hd he he'

private theorem residual_even (h : Exposure H j W R P) (hw : Even W.card) :
    Even R.card := by
  induction h with
  | nil => exact hw
  | cons hx hy _ ih => exact ih (even_rest hw (mem_inter.mp hx).1 hy)

variable [Fintype V]

/-- At least one residual matching exists for every feasible history on
an even register. It also witnesses that later edges cannot reuse the first. -/
private theorem detach (h : Exposure H j W R P) (hw : Even W.card)
    (hm : Perfect W M) (hp : P ⊆ M) : Perfect R (M \ P) := by
  induction h generalizing M with
  | nil => simpa using hm
  | @cons j W R P x y hx hy ht ih =>
    have hw' := even_rest hw (mem_inter.mp hx).1 hy
    obtain ⟨N,hN⟩ := pairings_nonempty (residual_even ht hw')
    have hn := (attach ht (mem_pairings.mp hN)).1.no_new_edge
    have hm' := hm.remove (hp (mem_insert_self _ _))
    rw [rest_edge] at hm'
    have hp' : P ⊆ M.erase (edge x y) := by
      intro e he
      exact mem_erase.mpr ⟨fun h => hn (mem_union_left _ (h ▸ he)),hp (mem_insert_of_mem he)⟩
    rw [show M \ insert (edge x y) P = M.erase (edge x y) \ P by ext; simp; tauto]
    exact ih hw' hm' hp'

def completions (W : Finset V) (P : Finset (V × V)) :=
  (pairings W).filter fun M => P ⊆ M

/-- Normalized expectation of a residual test under the original uniform
matching conditioned on all the prescribed edges. -/
def givenEdges (W : Finset V) (P : Finset (V × V)) (f : Finset (V × V) → ℝ) : ℝ :=
  ((completions W P).card : ℝ)⁻¹ * ∑ M ∈ completions W P, f (M \ P)

private theorem completion_sum (h : Exposure H j W R P) (hw : Even W.card)
    {A : Type} [AddCommMonoid A] (f : Finset (V × V) → A) :
    (∑ M ∈ completions W P, f (M \ P)) = ∑ N ∈ pairings R, f N := by
  refine sum_bij' (fun M _ => M \ P) (fun N _ => P ∪ N) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro M hM
    obtain ⟨hm,hp⟩ := mem_filter.mp hM
    exact mem_pairings.mpr (detach h hw (mem_pairings.mp hm) hp)
  · intro N hN
    exact mem_filter.mpr ⟨mem_pairings.mpr (attach h (mem_pairings.mp hN)).1,subset_union_left⟩
  · intro M hM
    exact union_sdiff_of_subset (mem_filter.mp hM).2
  · intro N hN
    exact union_sdiff_cancel_left (attach h (mem_pairings.mp hN)).2

/-- The conditioning event has positive mass. Every possible residual
matching occurs once, so every residual test has its uniform expectation. -/
theorem conditional_law (h : Exposure H j W R P) (hw : Even W.card) :
    0 < (completions W P).card ∧ (completions W P).card = (pairings R).card ∧
      ∀ f : Finset (V × V) → ℝ, givenEdges W P f = pairingAvg R f := by
  have hc : (completions W P).card = (pairings R).card := by
    simpa using completion_sum h hw (fun _ => (1 : ℕ))
  refine ⟨hc.symm ▸ card_pos.mpr (pairings_nonempty (residual_even h hw)),hc,fun f => ?_⟩
  rw [givenEdges, hc, completion_sum h hw f, pairingAvg]

/-- Every matching admits the entire promised exposure window. This
construction follows the least-site rule of the existing prefix count,
and the crossings of the exposed set give exactly that count. -/
theorem prefix_exists (hm : Perfect W M) (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card)
    (hj : j ≤ ⌈((W ∩ H).card : ℝ) / 2⌉₊) :
    ∃ R P, Exposure H j W R P ∧ P ⊆ M ∧ prefixCount j W H M = crossings H P := by
  rw [reveal_count] at hj
  induction j generalizing W M with
  | zero => exact ⟨W,∅,.nil _,empty_subset _,by simp [prefixCount,crossings]⟩
  | succ j ih =>
    have h : (W ∩ H).Nonempty := card_pos.mp (by omega)
    let x := (W ∩ H).min' h
    have hx : x ∈ W ∩ H := min'_mem _ h
    obtain ⟨y,hy,he⟩ := hm.partner (mem_inter.mp hx).1
    have hm' := hm.remove he
    rw [rest_edge] at hm'
    obtain ⟨hs,hc⟩ := smaller_preserved (y := y) hx hle
    obtain ⟨R,P,ht,hp,hk⟩ := ih hm' hs (by omega)
    have hn : edge x y ∉ P := fun he' => (mem_erase.mp (hp he')).1 rfl
    refine ⟨R,insert (edge x y) P,.cons hx hy ht,?_,?_⟩
    · exact insert_subset_iff.mpr ⟨he,hp.trans (erase_subset _ _)⟩
    · rw [prefixCount_step j h (x := x) rfl hy he hm,crossings_insert H hn,hk]

private theorem balance (h : Exposure H j W R P) (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card) :
    (R ∩ H).card ≤ (R ∩ Hᶜ).card ∧ (W ∩ H).card ≤ (R ∩ H).card + 2*j := by
  induction h with
  | nil => exact ⟨hle,by simp⟩
  | @cons j W R P x y hx _ _ ih =>
    obtain ⟨hs,hc⟩ := smaller_preserved (y := y) hx hle
    obtain ⟨hr,ht⟩ := ih hs
    exact ⟨hr,by omega⟩

/-- At any feasible history before the last promised reveal, a new
choice exists and the exact conditional estimates in SM S8 hold for
every possible next choice. No independence between reveals is assumed. -/
theorem conditional_crossing (h : Exposure H j W R P) (hw : Even W.card)
    (hle : (W ∩ H).card ≤ (W ∩ Hᶜ).card) (hj : j < ⌈((W ∩ H).card : ℝ) / 2⌉₊) :
    0 < (completions W P).card ∧ (R ∩ H).Nonempty ∧
    ∀ x ∈ R ∩ H,
      let A : ℝ := (R ∩ H).card
      let B : ℝ := (R ∩ Hᶜ).card
      let p := givenEdges W P (partnerTest R x (fun y => if y ∈ Hᶜ then 1 else 0))
      let m := givenEdges W P (partnerTest R x (fun y => edgeFactor H (edge x y)))
      p = B / (A + B - 1) ∧ 1/2 ≤ p ∧ m = 1 - p/5 ∧ m ≤ 9/10 := by
  obtain ⟨hp,_,hs⟩ := conditional_law h hw
  obtain ⟨hr,hc⟩ := balance h hle
  rw [reveal_count] at hj
  refine ⟨hp,card_pos.mp (by omega),fun x hx => ?_⟩
  dsimp only
  rw [hs, hs]
  exact ⟨crossing_probability (residual_even h hw) hx,
    crossing_conditional (residual_even h hw) hx hr⟩

end
end Paper.ReleaseMixing
