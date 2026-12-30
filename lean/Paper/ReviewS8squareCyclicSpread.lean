import Paper.ReviewS8squareCyclicTrace

/-!
# Ancestry of every swap on a matching
-/

set_option autoImplicit false
namespace Paper.ReviewS8squareCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ReviewSlide
open scoped Classical
noncomputable section


variable {es : List Edge} {S : ℕ → Labels}

theorem Trace.subset (h : Trace es S) {V : Labels} (h₀ : S 0 ⊆ V)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V) : S es.length ⊆ V := by
  suffices ∀ t ≤ es.length, S t ⊆ V from this _ le_rfl
  intro t
  induction t with
  | zero => exact fun _ => h₀
  | succ t ih =>
    intro ht x hx
    by_cases hp : x ∈ S t
    · exact ih (by omega) hp
    have hm := h.moves t ht x (fun hiff => hp (hiff.mpr hx))
    have hmem : listEdgeFn es t ∈ es := by
      rw [listEdgeFn,dif_pos (show t < es.length from ht)]
      exact List.get_mem _ _
    obtain ⟨h₁,h₂⟩ := he _ hmem
    exact hm.2.elim (fun heq => heq ▸ h₁) (fun heq => heq ▸ h₂)

/-- On disjoint edges, a newly black site has an original black neighbour in that layer. -/
theorem Trace.neighbour (h : Trace es S)
    (hdis : es.Pairwise fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)
    (y : Point) (hy : y ∈ S es.length) :
    y ∈ S 0 ∨ ∃ e ∈ es, ∃ x ∈ S 0,
      (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1) := by
  induction es generalizing S with
  | nil => exact Or.inl hy
  | cons e es ih =>
    obtain ⟨hd,hpair⟩ := List.pairwise_cons.mp hdis
    have step (z : Point) (hz : z ∈ S 1) (hz' : z ∉ S 0) :
        (¬(e.1 ∈ S 0 ↔ e.2 ∈ S 0)) ∧ (z = e.1 ∨ z = e.2) :=
      by simpa [listEdgeFn] using h.moves 0 (by simp) z (fun hh => hz' (hh.mpr hz))
    have ht : Trace es (fun j => S (1+j)) := Trace.right (es := [e]) h
    have hy' : y ∈ S (1 + es.length) := by simpa [add_comm] using hy
    rcases ih ht hpair hy' with hprev|⟨f,hf,x,hx,hxy⟩
    · by_cases hold : y ∈ S 0
      · exact Or.inl hold
      obtain ⟨hne,he⟩ := step y hprev hold
      refine Or.inr ⟨e,List.mem_cons_self,?_⟩
      rcases he with rfl|rfl
      · exact ⟨e.2,by tauto,Or.inr ⟨rfl,rfl⟩⟩
      · exact ⟨e.1,by tauto,Or.inl ⟨rfl,rfl⟩⟩
    refine Or.inr ⟨f,List.mem_cons_of_mem _ hf,x,?_,hxy⟩
    apply Classical.byContradiction
    intro hn
    have hh := (step x hx hn).2
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hd f hf
    rcases hh with rfl|rfl <;> rcases hxy with hxy|hxy <;> first
      | exact h₁ hxy.1
      | exact h₂ hxy.1
      | exact h₃ hxy.1
      | exact h₄ hxy.1

theorem Trace.one_layer (h : Trace es S)
    (hnn : ∀ e ∈ es, ptDist e.1 e.2 = 1)
    (hdis : es.Pairwise fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)
    (y : Point) (hy : y ∈ S es.length) :
    ∃ x ∈ S 0, ptDist x y ≤ 1 := by
  rcases h.neighbour hdis y hy with hx|⟨e,he,x,hx,hxy⟩
  · exact ⟨y,hx,by unfold ptDist natDist; omega⟩
  refine ⟨x,hx,?_⟩
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hnn _ he).le
  rw [ptDist_symm]
  exact (hnn _ he).le


end
end Paper.ReviewS8squareCyclic
