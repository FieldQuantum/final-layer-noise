import Paper.ReviewSlideCyclicCut
import Paper.ReviewSlideJoint

/-!
# Projector invariance and causal reordering for any physical cut
-/

set_option autoImplicit false
namespace Paper.ReviewSlideCyclic
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid hiding cellSites cell_width_bounds
open Paper.LocalGeometry Paper.SwapScheduleConcrete Paper.CircuitDisintegration
open Paper.LocalEstimateConcrete Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open Paper.ShellCut (Cut incident imagePart localList localList_inside)
open Paper.ReviewSlide
open scoped Classical
noncomputable section

variable {σ : ℕ → Fin 4} {L d K r : ℕ}

namespace Projector
open Paper.ReviewSlide.Cut (Circuit pull pull_cons outside_pull weight weight_pull joint joint_weight joint_pull
  conditional conditional_state conditional_scale conditional_trace projector pull_matrix Represents weight_trace)


abbrev bond (k : Index σ L d) := (edges σ L d).get k

abbrev ancestor (A : Finset (Site L)) (k : Index σ L d) := ShellCut.reaches σ L d A k

theorem outside {A : Finset (Site L)} {k : Index σ L d} (hk : ¬ ancestor A k) :
    (bond k).1 ∉ A ∧ (bond k).2 ∉ A := by
  have ht : ShellCut.layerOf σ L d k + 1 ≤ d := (ShellCut.layerOf_spec σ L d k).1
  exact ⟨fun hh => hk ⟨_,hh,Or.inl (ShellCut.fwdPath_stay_le ht _)⟩,
    fun hh => hk ⟨_,hh,Or.inr (ShellCut.fwdPath_stay_le ht _)⟩⟩

theorem earlier {i j : Index σ L d} (hlt : i < j)
    {x : Site L} (hx : incident σ L d i x) (hx' : incident σ L d j x)
    {A : Finset (Site L)} (hj : ancestor A j) : ancestor A i := by
  obtain ⟨a,ha,y,hy,hp⟩ := hj.over
  have hstep := ShellCut.Cut.adjacent hx' hy (ShellCut.incident_later hlt hx hx')
  have h := ShellCut.fwdPath_trans hstep hp
  exact ⟨a,ha,hx.elim (fun he => Or.inl (he ▸ h)) (fun he => Or.inr (he ▸ h))⟩

theorem precursor {A : Finset (Site L)} {i j : Index σ L d}
    (hlt : i < j) (hi : ¬ ancestor A i) (hj : ancestor A j) :
    (bond i).1 ≠ (bond j).1 ∧ (bond i).1 ≠ (bond j).2 ∧
      (bond i).2 ≠ (bond j).1 ∧ (bond i).2 ≠ (bond j).2 :=
  ⟨fun he => hi (earlier hlt (Or.inl rfl) (Or.inl he) hj),
   fun he => hi (earlier hlt (Or.inl rfl) (Or.inr he) hj),
   fun he => hi (earlier hlt (Or.inr rfl) (Or.inl he) hj),
   fun he => hi (earlier hlt (Or.inr rfl) (Or.inr he) hj)⟩

def gates (ks : List (Index σ L d)) (U : Index σ L d → Gate EdgeSpace) :
    Circuit (Site L) := ks.map fun k => ((bond k).1,(bond k).2,U k)

def selected (ks : List (Index σ L d)) (A : Finset (Site L)) :=
  ks.filter fun k => decide (ancestor A k)

theorem cancellation (ks : List (Index σ L d)) (ho : ks.Pairwise (· < ·))
    (U : Index σ L d → Gate EdgeSpace) {A R : Finset (Site L)} (hr : R ⊆ A)
    (z : ↥R → Bool) :
    pull (gates ks U) R z = pull (gates (selected ks A) U) R z := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have ⟨hlt,hord⟩ := List.pairwise_cons.mp ho
    funext ψ
    change pull (((bond k).1,(bond k).2,U k)::gates ks U) R z ψ = _
    rw [pull_cons,ih hord]
    by_cases hk : ancestor A k
    · rw [show selected (k::ks) A = k::selected ks A by simp [selected,hk]]
      exact (pull_cons (gates (selected ks A) U) R z ψ (bond k) (U k)).symm
    rw [show selected (k::ks) A = selected ks A by simp [selected,hk]]
    have he := outside hk
    have hR : (bond k).1 ∉ R ∧ (bond k).2 ∉ R :=
      ⟨fun h => he.1 (hr h),fun h => he.2 (hr h)⟩
    have hg : ∀ g ∈ gates (selected ks A) U, (bond k).1 ≠ g.1 ∧
        (bond k).1 ≠ g.2.1 ∧ (bond k).2 ≠ g.1 ∧ (bond k).2 ≠ g.2.1 := by
      intro g h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      obtain ⟨hmem,hanc⟩ := List.mem_filter.mp hj
      exact precursor (hlt j hmem) hk (of_decide_eq_true hanc)
    rw [outside_pull _ _ _ hR hg,applyGate_star_mul
      (edges_proper (List.get_mem (edges σ L d) k)).1]

theorem inserted (P : ShellCut.Cut σ L d) (U W : Index σ L d → Gate EdgeSpace)
    {A R : Finset (Site L)} (hr : R ⊆ A)
    (hw : ∀ k ∈ P.indices, ancestor A k → W k = U k)
    (z : ↥R → Bool) :
    pull (gates P.indices W) R z = pull (gates (selected P.indices A) U) R z := by
  have ho : P.indices.Pairwise (· < ·) := List.Pairwise.filter _ (by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij)
  rw [cancellation _ ho W hr]
  have he : gates (selected P.indices A) W = gates (selected P.indices A) U := by
    refine List.map_congr_left fun k hk => ?_
    exact congrArg (fun Q => ((bond k).1,(bond k).2,Q))
      (hw k (List.mem_filter.mp hk).1 (of_decide_eq_true (List.mem_filter.mp hk).2))
  rw [he]

def live (P : ShellCut.Cut σ L d) (k : Index σ L d) :=
  k ∈ P.retained ∧ ancestor P.allowed k

def locations (σ : ℕ → Fin 4) (L d : ℕ) := List.finRange (edges σ L d).length

def relevant (P : ShellCut.Cut σ L d) (E : Finset (Site L)) :=
  selected (locations σ L d) (P.allowed ∪ E)

def preceding (P : ShellCut.Cut σ L d) (E : Finset (Site L)) :=
  (relevant P E).filter fun k => !decide (live P k)

def terminal (P : ShellCut.Cut σ L d) := selected P.indices P.allowed

theorem increasing (σ : ℕ → Fin 4) (L d : ℕ) : (locations σ L d).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j _ _ hij
  simpa [locations] using hij

theorem terminal_eq (P : ShellCut.Cut σ L d) (E : Finset (Site L)) :
    (relevant P E).filter (fun k => decide (live P k)) = terminal P := by
  unfold relevant terminal selected ShellCut.Cut.indices locations
  rw [List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro k _
  have ha : ancestor P.allowed k → ancestor (P.allowed ∪ E) k := by
    rintro ⟨a,ha,hp⟩
    exact ⟨a,mem_union_left _ ha,hp⟩
  apply Bool.eq_iff_iff.mpr
  simp only [live,Bool.and_eq_true,decide_eq_true_eq]
  tauto

theorem successor (P : ShellCut.Cut σ L d) {E : Finset (Site L)} (he : Disjoint E P.region)
    {i j : Index σ L d} (hlt : i < j) (hi : live P i)
    (hj : ancestor (P.allowed ∪ E) j) (hn : ¬ live P j) :
    (bond i).1 ≠ (bond j).1 ∧ (bond i).1 ≠ (bond j).2 ∧
      (bond i).2 ≠ (bond j).1 ∧ (bond i).2 ≠ (bond j).2 := by
  have contra (x : Site L) (hx : incident σ L d i x) (hx' : incident σ L d j x) : False := by
    have hret := P.forward i hi.1 hi.2 j hlt _ hx hx'
    obtain ⟨a,ha,hp⟩ := hj
    rcases mem_union.mp ha with ha | ha
    · exact hn ⟨hret,a,ha,hp⟩
    have hreach : ancestor {a} j := ⟨a,mem_singleton_self _,hp⟩
    exact disjoint_left.mp he ha (P.stays i hi.1 hi.2 a (earlier hlt hx hx' hreach))
  exact ⟨fun h => contra _ (Or.inl rfl) (Or.inl h),fun h => contra _ (Or.inl rfl) (Or.inr h),
    fun h => contra _ (Or.inr rfl) (Or.inl h),fun h => contra _ (Or.inr rfl) (Or.inr h)⟩

theorem commute (ks : List (Index σ L d)) (U : Index σ L d → Gate EdgeSpace)
    (f : Index σ L d → Bool)
    (ho : ks.Pairwise (· < ·))
    (hc : ∀ i ∈ ks, ∀ j ∈ ks, i < j → f i = true → f j = false →
      (bond i).1 ≠ (bond j).1 ∧ (bond i).1 ≠ (bond j).2 ∧
      (bond i).2 ≠ (bond j).1 ∧ (bond i).2 ≠ (bond j).2)
    (ψ : State (Site L)) :
    applyGateList (gates ks U) ψ =
      applyGateList (gates (ks.filter f) U)
        (applyGateList (gates (ks.filter fun k => !f k) U) ψ) := by
  induction ks generalizing ψ with
  | nil => rfl
  | cons k ks ih =>
    have ⟨hlt,hord⟩ := List.pairwise_cons.mp ho
    have h := ih hord (fun i hi j hj => hc i (List.mem_cons_of_mem k hi) j
      (List.mem_cons_of_mem k hj)) (applyGate (bond k) (U k) ψ)
    cases hk : f k
    · simp only [List.filter_cons,hk,Bool.false_eq_true,if_false,Bool.not_false,if_true]
      exact h
    · simp only [List.filter_cons,hk,if_true,Bool.not_true,Bool.false_eq_true,if_false]
      refine h.trans (congrArg (applyGateList (gates (ks.filter f) U)) ?_)
      apply applyGateList_comm_gate
      intro g hg
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
      have ⟨hm,hf⟩ := List.mem_filter.mp hj
      exact hc k List.mem_cons_self j (List.mem_cons_of_mem k hm) (hlt j hm) hk
        (by simpa using hf)

theorem reorder (P : ShellCut.Cut σ L d) {E : Finset (Site L)} (he : Disjoint E P.region)
    (U : Index σ L d → Gate EdgeSpace) (ψ : State (Site L)) :
    applyGateList (gates (relevant P E) U) ψ = applyGateList (gates (terminal P) U)
      (applyGateList (gates (preceding P E) U) ψ) := by
  rw [← terminal_eq P E]
  apply commute _ _ (fun k => decide (live P k)) ((increasing σ L d).filter _)
  intro i _ j hj hlt hi hn
  exact successor P he hlt (of_decide_eq_true hi)
    (of_decide_eq_true (List.mem_filter.mp hj).2) (of_decide_eq_false hn)


end Projector

end
end Paper.ReviewSlideCyclic
