import Paper.ReviewIteratePorts
import Paper.EmpiricalRoutingWidth

/-!
# SM S10. Matching-specific physical light cones

The strip bound in the general sampler expands by a full lattice step
at every layer. The numerical table uses the tighter cone in which a
layer adds only actual neighbours of the currently active sites.
This selection preserves exact local event probabilities.
-/

set_option autoImplicit false
namespace Paper.Empirical.Cuts.Routing

open Finset FinalLayer Paper.Circuit Paper.LightCone Paper.CycleCircuit
open Paper.Strip (Layer)
noncomputable section

variable {L : ℕ}

def meets (C : Finset (Site L)) (g : Occurrence L) : Bool :=
  decide (g.1 ∈ C ∨ g.2.1 ∈ C)

def kept (C : Finset (Site L)) (l : Layer L) : Layer L := l.filter (meets C)

theorem kept_iff (C : Finset (Site L)) (l : Layer L) (g : Occurrence L) :
    g ∈ kept C l ↔ g ∈ l ∧ (g.1 ∈ C ∨ g.2.1 ∈ C) := by
  simp [kept,meets]

def grow (C : Finset (Site L)) (l : Layer L) : Finset (Site L) :=
  C ∪ ((kept C l).map Prod.fst).toFinset ∪ ((kept C l).map (fun g => g.2.1)).toFinset

theorem grow_iff (C : Finset (Site L)) (l : Layer L) (i : Site L) :
    i ∈ grow C l ↔ (i ∈ C ∨ ∃ g ∈ kept C l, g.1 = i) ∨
      ∃ g ∈ kept C l, g.2.1 = i := by
  simp only [grow,mem_union,List.mem_toFinset,List.mem_map]

theorem subset_grow (C : Finset (Site L)) (l : Layer L) : C ⊆ grow C l :=
  fun i hi => (grow_iff C l i).mpr (Or.inl (Or.inl hi))

theorem endpoints (C : Finset (Site L)) (l : Layer L) {g : Occurrence L}
    (hg : g ∈ kept C l) : g.1 ∈ grow C l ∧ g.2.1 ∈ grow C l :=
  ⟨(grow_iff _ _ _).mpr (Or.inl (Or.inr ⟨g,hg,rfl⟩)),
    (grow_iff _ _ _).mpr (Or.inr ⟨g,hg,rfl⟩)⟩

theorem grow_ball (C : Finset (Site L)) {l : Layer L} (hl : ValidLayer l) :
    grow C l ⊆ ball C 1 := by
  have h (g : Occurrence L) (hg : g ∈ kept C l) :
      g.1 ∈ ball C 1 ∧ g.2.1 ∈ ball C 1 := by
    obtain ⟨h₁,h₂⟩ := (kept_iff _ _ _).mp hg
    exact edge_in_ball_one (e := (g.1,g.2.1)) (hl.1 g h₁).2 h₂
  intro i hi
  rcases (grow_iff _ _ _).mp hi with (hC|⟨g,hg,rfl⟩)|⟨g,hg,rfl⟩
  · exact subset_ball C 1 hC
  · exact (h g hg).1
  · exact (h g hg).2

/-- Both the input and output lists are in reverse chronological order. -/
def tight : Finset (Site L) → List (Layer L) → List (Layer L)
  | _, [] => []
  | C, l :: ls => kept C l :: tight (grow C l) ls

theorem tight_length (C : Finset (Site L)) (ls : List (Layer L)) :
    (tight C ls).length = ls.length := by
  induction ls generalizing C with
  | nil => rfl
  | cons l ls ih => simp only [tight,List.length_cons,ih]

theorem tight_sub (C : Finset (Site L)) (ls : List (Layer L)) {l : Layer L}
    (hl : l ∈ tight C ls) : ∃ k ∈ ls, l.Sublist k := by
  induction ls generalizing C with
  | nil => contradiction
  | cons k ls ih =>
    rcases List.mem_cons.mp hl with rfl | h
    · exact ⟨k,List.mem_cons_self, List.filter_sublist⟩
    obtain ⟨m,hm,he⟩ := ih _ h
    exact ⟨m,List.mem_cons_of_mem _ hm,he⟩

theorem tight_ball (C : Finset (Site L)) (ls : List (Layer L))
    (hv : ∀ l ∈ ls, ValidLayer l) (g : Occurrence L) (hg : g ∈ (tight C ls).flatten) :
    g.1 ∈ ball C ls.length ∧ g.2.1 ∈ ball C ls.length := by
  induction ls generalizing C with
  | nil => contradiction
  | cons l ls ih =>
    have hgrow := grow_ball C (hv l List.mem_cons_self)
    have hb : ball (grow C l) ls.length ⊆ ball C (l::ls).length := by
      intro i hi
      obtain ⟨_,j,hj,hij⟩ := mem_filter.mp hi
      rw [List.length_cons,Nat.add_comm]
      exact ball_ball_subset C 1 ls.length (mem_filter.mpr ⟨mem_univ _,j,hgrow hj,hij⟩)
    simp only [tight,List.flatten_cons,List.mem_append] at hg
    rcases hg with hg|hg
    · have he := endpoints C l hg
      exact ⟨hb (subset_ball _ _ he.1),hb (subset_ball _ _ he.2)⟩
    · have he := ih _ (fun k hk => hv k (List.mem_cons_of_mem _ hk)) hg
      exact ⟨hb he.1,hb he.2⟩

private theorem cut_layer {C : Finset (Site L)} {l : Layer L} (hl : ValidLayer l)
    {O : State (Site L) → State (Site L)} (hO : SupportedOn C O)
    (ψ : State (Site L)) :
    innerState (applyGateList l ψ) (O (applyGateList l ψ)) =
      innerState (applyGateList (kept C l) ψ) (O (applyGateList (kept C l) ψ)) := by
  let rest := l.filter fun g => !meets C g
  have hsplit : applyGateList l ψ = applyGateList rest (applyGateList (kept C l) ψ) := by
    apply layer_split_comm l (meets C)
    intro g hg f hf hp hq
    apply hl.2 g hg f hf
    intro he
    have h : meets C g = meets C f := by simp [meets,(Prod.mk.inj he).1,(Prod.mk.inj he).2]
    simp [hp,hq] at h
  have hr (g : Occurrence L) (hg : g ∈ rest) : g.1 ∉ C ∧ g.2.1 ∉ C := by
    simpa [meets] using (List.mem_filter.mp hg).2
  rw [hsplit,innerState_cancel_outside hO rest (fun g h => (hl.1 g (List.mem_filter.mp h).1).1) hr]

theorem tight_expectation (ls : List (Layer L)) (hv : ∀ l ∈ ls, ValidLayer l)
    (C : Finset (Site L)) (O : State (Site L) → State (Site L)) (hO : SupportedOn C O)
    (ψ : State (Site L)) :
    innerState (applyLayers ls.reverse ψ) (O (applyLayers ls.reverse ψ)) =
      innerState (applyLayers (tight C ls).reverse ψ) (O (applyLayers (tight C ls).reverse ψ)) := by
  induction ls generalizing C O with
  | nil => rfl
  | cons l ls ih =>
    have hl := hv l List.mem_cons_self
    have hp (g : Occurrence L) (hg : g ∈ kept C l) : g.1 ≠ g.2.1 :=
      (hl.1 g ((kept_iff _ _ _).mp hg).1).1
    have ho := conjugate_supportedOn (subset_grow C l) hO (kept C l)
      (fun _ hg => endpoints C l hg)
    have last (ls : List (Layer L)) (k : Layer L) :
        applyLayers (ls ++ [k]) ψ = applyGateList k (applyLayers ls ψ) := by
      simp only [applyLayers,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have eq := ih (fun k hk => hv k (List.mem_cons_of_mem _ hk)) _ _ ho
    rw [tight,List.reverse_cons,List.reverse_cons,last,last,cut_layer hl hO]
    exact (applyGateList_adjoint _ hp _ _).trans
      (eq.trans (applyGateList_adjoint _ hp _ _).symm)

end
end Paper.Empirical.Cuts.Routing
