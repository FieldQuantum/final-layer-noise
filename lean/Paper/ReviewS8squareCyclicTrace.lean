import Paper.ReviewS8squareCyclicEvents

/-!
# Splitting an actual trajectory without changing its number of unequal gates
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


/-- A swap history indexed immediately before and after each actual gate. -/
structure Trace (es : List Edge) (S : ℕ → Labels) : Prop where
  moves : follows es.length (listEdgeFn es) S
  copies : Copies es.length (listEdgeFn es) S

def changes (es : List Edge) (S : ℕ → Labels) :=
  (active es.length (listEdgeFn es) S).card

variable {es fs : List Edge} {S : ℕ → Labels}

theorem index_left {j : ℕ} (hj : j < es.length) :
    listEdgeFn (es ++ fs) j = listEdgeFn es j := by
  have hh : j < (es ++ fs).length := by rw [List.length_append]; omega
  rw [listEdgeFn,dif_pos hh,listEdgeFn,dif_pos hj]
  simp only [List.get_eq_getElem,List.getElem_append_left hj]

theorem index_right {j : ℕ} (hj : j < fs.length) :
    listEdgeFn (es ++ fs) (es.length+j) = listEdgeFn fs j := by
  have hh : es.length+j < (es ++ fs).length := by rw [List.length_append]; omega
  rw [listEdgeFn,dif_pos hh,listEdgeFn,dif_pos hj]
  simp only [List.get_eq_getElem,List.getElem_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem Trace.left (h : Trace (es ++ fs) S) : Trace es S where
  moves := by
    intro t ht x hx
    have hm := h.moves t (by rw [List.length_append]; omega) x hx
    rwa [index_left ht] at hm
  copies := by
    intro t ht
    have hc := h.copies t (by rw [List.length_append]; omega)
    rwa [index_left ht] at hc

theorem Trace.right (h : Trace (es ++ fs) S) : Trace fs (fun j => S (es.length+j)) where
  moves := by
    intro t ht x hx
    have hm := h.moves (es.length+t) (by rw [List.length_append]; omega) x hx
    rwa [index_right ht] at hm
  copies := by
    intro t ht
    have hc := h.copies (es.length+t) (by rw [List.length_append]; omega)
    rwa [index_right ht] at hc

theorem changes_sum (es : List Edge) (S : ℕ → Labels) :
    changes es S = ∑ j ∈ range es.length,
      if ¬((listEdgeFn es j).1 ∈ S j ↔ (listEdgeFn es j).2 ∈ S j) then 1 else 0 := by
  rw [changes,active,card_eq_sum_ones,sum_filter]

theorem changes_append (es fs : List Edge) (S : ℕ → Labels) :
    changes (es ++ fs) S = changes es S + changes fs (fun j => S (es.length+j)) := by
  rw [changes_sum,List.length_append,sum_range_add,changes_sum,changes_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [index_left (mem_range.mp hi)]
  refine sum_congr rfl fun i hi => ?_
  rw [index_right (mem_range.mp hi)]

theorem coin_trace {H : Labels} {b : GroupBranch} (hb : b ∈ Coins.paths [] es H) :
    Trace es b.state ∧ b.state 0 = H ∧ b.state es.length = b.cur := by
  obtain ⟨hcur,hm,c,hc,h₀⟩ :=
    (runGroupPrefix_props es es.length le_rfl (Coins.inputs [] H)
      (fun _ hu => Coins.input_pos hu) (fun _ hu => (Coins.input_weight hu).2)).2.2.1 b hb
  simp only [Coins.inputs,Coins.additions,List.map_cons,List.map_nil,List.mem_singleton] at hc
  subst c
  exact ⟨⟨hm,prefix_copies es es.length (Coins.inputs [] H) b hb⟩,h₀,hcur⟩


end
end Paper.ReviewS8squareCyclic
