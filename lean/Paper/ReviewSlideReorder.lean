import Paper.ReviewSlideProjector

/-!
# Causal reordering on the ancestor list for a single common exterior
-/

set_option autoImplicit false
namespace Paper.ReviewSlide
open Finset MeasureTheory Real FinalLayer
open Paper.Circuit Paper.LightCone Paper.FixedInterfaces Paper.HaarMeasure
open Paper.CoarseGrid Paper.LocalGeometry Paper.SwapScheduleConcrete
open Paper.CircuitDisintegration Paper.LocalEstimateConcrete
open Paper.CycleCircuit
open Paper.CycleCircuit.Local (threshold depth_large log_large)
open scoped Classical
noncomputable section

namespace Cut
variable {L d K r : ℕ}

def live (P : Plan L d K r) (k : Location L d) :=
  k ∈ P.retained ∧ ancestor P.allowed k

def locations (L d : ℕ) := List.finRange (circuitEdges L d).length

def relevant (P : Plan L d K r) (E : Finset (Site L)) :=
  selected (locations L d) (P.allowed ∪ E)

def preceding (P : Plan L d K r) (E : Finset (Site L)) :=
  (relevant P E).filter fun k => !decide (live P k)

def terminal (P : Plan L d K r) := selected P.indices P.allowed

theorem increasing (L d : ℕ) : (locations L d).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j _ _ hij
  simpa [locations] using hij

theorem terminal_eq (P : Plan L d K r) (E : Finset (Site L)) :
    (relevant P E).filter (fun k => decide (live P k)) = terminal P := by
  unfold relevant terminal selected Plan.indices locations
  rw [List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro k _
  have ha : ancestor P.allowed k → ancestor (P.allowed ∪ E) k := by
    rintro ⟨a,ha,x,hx,hp⟩
    exact ⟨a,mem_union_left _ ha,x,hx,hp⟩
  apply Bool.eq_iff_iff.mpr
  simp only [live,Bool.and_eq_true,decide_eq_true_eq]
  tauto

theorem successor (P : Plan L d K r) {E : Finset (Site L)} (he : Disjoint E P.region)
    {i j : Location L d} (hlt : i < j) (hi : live P i)
    (hj : ancestor (P.allowed ∪ E) j) (hn : ¬ live P j) :
    (bond i).1 ≠ (bond j).1 ∧ (bond i).1 ≠ (bond j).2 ∧
      (bond i).2 ≠ (bond j).1 ∧ (bond i).2 ≠ (bond j).2 := by
  rcases (gateLayer_mono hlt.le).eq_or_lt with heq | ht
  · exact same_layer_disjoint hlt.ne heq
  obtain ⟨hk,a,ha,y,hy,hp⟩ := hi
  obtain ⟨l,hg⟩ := (mem_filter.mp hk).2
  obtain ⟨m,_,ham⟩ := mem_biUnion.mp ha
  have hlm : l = m := by
    by_contra hne
    have hy' : y ∈ (P.box l).sites := hy.elim (fun h => h ▸ hg.1) (fun h => h ▸ hg.2.1)
    have hsep := P.sep l m hne y hy' a ((P.box m).allowed_sub P.regime ham)
    have hd := causalPath_dist_le hp
    omega
  subst m
  have hi' := (gateLayer_spec L d i).1
  have hj' := (gateLayer_spec L d j).1
  have hm := (gateLayer_spec L d j).2
  have hdi : gridDist (bond i).1 (bond i).2 = 1 :=
    (circuitEdges_proper (List.get_mem _ i)).2
  have hdj : gridDist (bond j).1 (bond j).2 = 1 :=
    (circuitEdges_proper (List.get_mem _ j)).2
  have contra (x : Site L) (hx : x = (bond i).1 ∨ x = (bond i).2)
      (hx' : x = (bond j).1 ∨ x = (bond j).2) : False := by
    have hstep (w : Site L) (hw : w = (bond j).1 ∨ w = (bond j).2) :
        CausalPath L d (gateLayer L d i + 1) x (gateLayer L d j + 1) w := by
      have hstay : CausalPath L d (gateLayer L d i + 1) x (gateLayer L d j) x :=
        causalPath_stay_le ht x
      rcases hx' with rfl|rfl <;> rcases hw with rfl|rfl
      · exact CausalPath.stay hstay
      · exact CausalPath.cross hstay (Or.inl hm)
      · exact CausalPath.cross hstay (Or.inr hm)
      · exact CausalPath.stay hstay
    have hinside (w : Site L) (hw : w = (bond j).1 ∨ w = (bond j).2) :
        w ∈ (P.box l).sites := by
      by_contra hn'
      exact terminalG_causal_separation hi' hg hdi hy hx ham hp hj' hn' (hstep w hw)
    have htch : (bond j).1 = (bond i).1 ∨ (bond j).1 = (bond i).2 ∨
        (bond j).2 = (bond i).1 ∨ (bond j).2 = (bond i).2 := by
      rcases hx' with rfl|rfl <;> tauto
    have hnext := terminalG_forward_closed (show gateLayer L d i + 1 < d by omega) hg
      ⟨hinside _ (Or.inl rfl),hinside _ (Or.inr rfl)⟩ hdj htch
    have hgj : j ∈ P.retained := by
      refine mem_filter.mpr ⟨mem_univ _,l,hnext.1,hnext.2.1,
        farFrom_mono hnext.2.2.1 (by omega),farFrom_mono hnext.2.2.2 (by omega)⟩
    obtain ⟨z,hz,w,hw,hpath⟩ := hj
    rcases mem_union.mp hz with hz | hz
    · exact hn ⟨hgj,z,hz,w,hw,hpath⟩
    · have hno : z ∉ (P.box l).sites := fun h => disjoint_left.mp he hz (P.contains h)
      exact terminalG_causal_separation hi' hg hdi hy hx ham hp le_rfl hno
        (causalPath_trans (hstep w hw) hpath)
  exact ⟨fun h => contra _ (Or.inl rfl) (Or.inl h),fun h => contra _ (Or.inl rfl) (Or.inr h),
    fun h => contra _ (Or.inr rfl) (Or.inl h),fun h => contra _ (Or.inr rfl) (Or.inr h)⟩

theorem commute (ks : List (Location L d)) (U : Location L d → Gate EdgeSpace)
    (f : Location L d → Bool)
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

theorem reorder (P : Plan L d K r) {E : Finset (Site L)} (he : Disjoint E P.region)
    (U : Location L d → Gate EdgeSpace) (ψ : State (Site L)) :
    applyGateList (gates (relevant P E) U) ψ = applyGateList (gates (terminal P) U)
      (applyGateList (gates (preceding P E) U) ψ) := by
  rw [← terminal_eq P E]
  apply commute _ _ (fun k => decide (live P k)) ((increasing L d).filter _)
  intro i _ j hj hlt hi hn
  exact successor P he hlt (of_decide_eq_true hi)
    (of_decide_eq_true (List.mem_filter.mp hj).2) (of_decide_eq_false hn)

end Cut

end
end Paper.ReviewSlide
