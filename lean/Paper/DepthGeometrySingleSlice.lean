import Paper.DepthGeometryNearest
import Paper.ShellCutCoefficient

/-!
# A positive shell history with one low-disagreement slice
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section


open Paper.DepthProof Paper.ShellJoint Paper.ShellCut Paper.SwapScheduleConcrete
open Paper.ShellTransfer Paper.CycleCircuit
open scoped Classical

namespace Examples

variable {L N K ℓ d j : ℕ} {P : Partition L (N*K) ℓ} {σ : ℕ → Fin 4}
  {V : Box} {I : Finset Incidence} {p : Point} {U H : Labels}

/-- Any one-site support touching the low end of the second axis can
have at most three disagreeing internal edges. -/
theorem singleton_changes (hp : p.2 = 0) (W : Labels) :
    disagreements W {p} ≤ 3 := by
  let C : Finset Edge := {(p,inc true p),(p,inc false p),((p.1-1,0),p)}
  have hs : badEdges (gridEdges W) {p} ⊆ C := by
    rintro ⟨x,y⟩ h
    obtain ⟨he,hne⟩ := mem_filter.mp h
    obtain ⟨_,_,b,rfl⟩ := mem_gridEdges.mp he
    simp only [mem_singleton] at hne
    by_cases hx : x = p
    · subst x
      cases b <;> simp [C]
    · have hy : inc b x = p := by tauto
      cases b
      · have h₁ : x.1+1 = p.1 := congrArg Prod.fst hy
        have h₂ := congrArg Prod.snd hy
        change x.2 = p.2 at h₂
        have heq : x = (p.1-1,0) := Prod.ext (by dsimp; omega) (h₂.trans hp)
        rw [hy,heq]; simp [C]
      · have h₂ : x.2+1 = p.2 := congrArg Prod.snd hy
        omega
  exact (card_le_card hs).trans (by
    unfold C
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) _))

/-- The odd matching leaves a site with second coordinate zero alone.
This applies to the first reversed layer even when some gates are omitted. -/
theorem first_unpaired (hσ : σ (d-1) = 1) (hV : V.sites ⊆ grid L) (hp : p.2 = 0)
    (I : Finset Incidence) : ∀ e ∈ reverseLayers σ L d V I 0, p ≠ e.1 ∧ p ≠ e.2 := by
  rintro ⟨x,y⟩ he
  obtain ⟨_,_,hy,hpar⟩ := (mem_layers_iff hV).mp (List.mem_reverse.mp he)
  rw [Nat.sub_zero,hσ] at hy hpar
  change x.2 % 2 = 1 at hpar
  change p ≠ x ∧ p ≠ y
  have hy' : y.2 = x.2+1 := congrArg Prod.snd hy
  constructor <;> intro heq <;> subst p <;> omega

theorem constant_kernel {W : Labels} {es : List Edge} (hint : Internal W es)
    (hw : p ∈ W) (he : ∀ e ∈ es, p ≠ e.1 ∧ p ≠ e.2) :
    kernel W es {p} {p} = 1 := by
  have hs : ({p} : Labels) ∈ W.powerset := mem_powerset.mpr (singleton_subset_iff.mpr hw)
  rw [kernel_value hint hs hs]
  clear hint
  induction es with
  | nil => simp [evalList]
  | cons e es ih =>
    obtain ⟨h₁,h₂⟩ := he e List.mem_cons_self
    have heq : e.1 ∈ ({p} : Labels) ↔ e.2 ∈ ({p} : Labels) := by simp [Ne.symm h₁,Ne.symm h₂]
    rw [evalList,gateStep,if_pos heq]
    exact ih (fun e he' => he _ (List.mem_cons_of_mem _ he'))

/-- An initial positive prefix can be completed by choosing the black
branch, preserving all its sites to the end. -/
theorem complete_prefix {W : Labels} {E : Layers} {S : ℕ → Labels} {k n : ℕ}
    (h : History W E k S) (he : ∀ i, Internal W (E i)) (hkn : k ≤ n) :
    ∃ T, History W E n T ∧ (∀ i ≤ k, T i = S i) ∧ S k ⊆ T n := by
  induction n, hkn using Nat.le_induction with
  | base => exact ⟨S,h,fun _ _ => rfl,Subset.rfl⟩
  | succ n hkn ih =>
    obtain ⟨T,hh,hT,hs⟩ := ih
    obtain ⟨U,hU,ht,hpos⟩ := increasing_flow (a := fun A => if A = T n then 1 else 0)
      (he n) (by intro A _; dsimp only; split <;> norm_num) (hh.inside n le_rfl) (by simp)
    refine ⟨_,hh.extend hU hpos,?_,?_⟩
    · intro i hi
      rw [Function.update_of_ne (by omega : i ≠ n+1),hT i hi]
    · rw [Function.update_self]
      exact hs.trans ht

/-- The Haar Pauli kernel admits a strictly positive diagonal. Thus a
prescribed nonempty initial support may survive unchanged at every gate. -/
theorem same_pauli {W : Type} [DecidableEq W] [Fintype W] (E : ℕ → Matching W)
    {c : Word W → ℝ} (hc : ∀ q, 0 ≤ c q) {q : Word W} (hq : 0 < c q) (n : ℕ) :
    0 < evolve E c n q := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    have hd : 0 < layerKernel (E n) q q := by
      rw [layerKernel,if_pos (fun x _ => rfl)]
      refine prod_pos fun e _ => ?_
      unfold pairKernel
      split_ifs <;> norm_num
    rw [evolve]
    exact (mul_pos ih hd).trans_le (single_le_sum
      (fun z _ => mul_nonneg (evolve_nonneg E hc n z) (layer_positive (E n) z q)) (mem_univ q))

/-- For a non-idle singleton the exact retained-label test succeeds
for every terminal set containing it, for every serialized gate schedule. -/
theorem singleton_retained {W : Type} [DecidableEq W] [Fintype W]
    {U H : Finset W} {family : Finset (Finset W)} {w : W}
    (hu : w ∈ U) (hh : w ∈ H) (hf : {w} ∈ family) (E : ℕ → Matching W) (n : ℕ) :
    H ∈ retainedLabels (evolve E (selected U (fun _ : Fin 0 => ∅) family) n) := by
  let q : Word W := fun y => if y = w then 1 else 0
  have hq : wordSupport q = {w} := by
    ext y
    by_cases hy : y = w <;> simp [wordSupport,q,hy]
  have hc : 0 < selected U (fun _ : Fin 0 => ∅) family q := by
    have hhit : hitsAll (fun _ : Fin 0 => (∅ : Set (Set W))) (wordSupport q) :=
      fun i => Fin.elim0 i
    rw [selected,if_pos ⟨hq.symm ▸ hf,hhit⟩,relaxed]
    refine prod_pos ?_
    intro y _
    by_cases hy : y = w
    · subst y
      norm_num [q,relaxedSite,color,hu]
    · simp [q,hy,relaxedSite]
  exact (mem_retainedLabels _ _).mpr ⟨q,same_pauli E
    (fun z => (selected_bound _ _ _ z).1) hc n,hq.symm ▸ singleton_subset_iff.mpr hh⟩
end Examples

end

end Paper.DepthGeometry
