import Paper.DepthGeometryHistory
import Paper.ShellJointRecordDefs
import Paper.DepthGeometryRegion

/-!
# Every realized record has strictly positive restricted swap mass
-/

set_option autoImplicit false

namespace Paper.DepthGeometry

open FinalLayer Finset

noncomputable section

open Paper.ShellCut Paper.DepthProof Paper.SwapScheduleConcrete Paper.ShellJoint
open scoped Classical

private theorem increasing_gate {V S : Labels} {e : Edge}
    (hS : S ⊆ V) (he : e.1 ∈ V ∧ e.2 ∈ V) :
    ∃ T ∈ V.powerset, S ⊆ T ∧ 0 < labelWeightPts e S T := by
  by_cases h : e.1 ∈ S ↔ e.2 ∈ S
  · exact ⟨S,mem_powerset.mpr hS,Subset.rfl,by simp [labelWeightPts,gateStep,h]⟩
  · refine ⟨black e S,mem_powerset.mpr (insert_subset he.1 (insert_subset he.2 hS)),
      fun x hx => mem_insert_of_mem (mem_insert_of_mem hx),?_⟩
    simp only [labelWeightPts,gateStep,if_neg h,↓reduceIte]
    split <;> norm_num

/-- Choosing the 11 branch at every disagreement preserves all black sites.
This branch contributes strictly positive mass for every finite schedule. -/
theorem increasing_flow {V S : Labels} {es : List Edge} {a : Labels → ℝ}
    (he : Internal V es) (ha : ∀ T ∈ V.powerset, 0 ≤ a T)
    (hS : S ∈ V.powerset) (hpos : 0 < a S) :
    ∃ T ∈ V.powerset, S ⊆ T ∧ 0 < flowList V es a T := by
  induction es generalizing S a with
  | nil => exact ⟨S,hS,Subset.rfl,hpos⟩
  | cons e es ih =>
    obtain ⟨R,hR,hSR,hpos'⟩ :=
      increasing_gate (mem_powerset.mp hS) (he e List.mem_cons_self)
    have hr : 0 < stepFlow V e a R := by
      unfold stepFlow
      exact (mul_pos hpos hpos').trans_le (single_le_sum
        (fun U hU => mul_nonneg (ha U hU) (labelWeightPts_nonneg e U R)) hS)
    obtain ⟨T,hT,hRT,ht⟩ := ih (fun f hf => he f (List.mem_cons_of_mem _ hf))
      (fun U _ => stepFlow_nonneg e ha U) hR hr
    exact ⟨T,hT,hSR.trans hRT,ht⟩


theorem positive_history {V U J X : Labels} {d : ℕ} {E : Layers} {ok : Labels → Prop}
    (hE : ∀ t < d, Internal V (E t)) (hU : U ⊆ V) (hX : X ⊆ U) (hok : ok X) :
    0 < ShellCut.mass d V U J (through E d) ok ∧
      ∃ S, History V E d S ∧ S 0 ⊆ U \ J ∧ Good d J ok (S d) := by
  have hsub : X \ J ⊆ U \ J := sdiff_subset_sdiff hX Subset.rfl
  have hv : X \ J ∈ V.powerset :=
    mem_powerset.mpr (hsub.trans (sdiff_subset.trans hU))
  have hseed : 0 < seedPts V (U \ J) (X \ J) := by
    rw [seedPts,if_pos hsub]
    positivity
  have ha : ∀ Y ∈ V.powerset, 0 ≤ seedPts V (U \ J) Y :=
    fun _ _ => seedPts_nonneg _ _ _
  obtain ⟨T,hT,hXT,hpos⟩ := increasing_flow (through_internal hE) ha hv hseed
  have hg : Good d J ok T :=
    ⟨X,hok,fun x hx => ⟨x,hXT hx,fun _ => by simp⟩⟩
  constructor
  · unfold ShellCut.mass
    exact hpos.trans_le (single_le_sum
      (fun Y hY => flowList_nonneg _ ha Y (mem_filter.mp hY).1)
      (mem_filter.mpr ⟨hT,hg⟩))
  · obtain ⟨S,hh,h₀,he⟩ := History.of_flow ha hE hT hpos
    refine ⟨S,hh,?_,he.symm ▸ hg⟩
    apply Classical.byContradiction
    intro hn
    rw [seedPts,if_neg hn] at h₀
    exact lt_irrefl _ h₀

/-- Neither the restricted flow sum nor its positive history predicate is
empty for an actual shell record, for any matching order. -/
theorem positive_record {L N K ℓ d : ℕ} {P : Partition L (N*K) ℓ}
    {v : Point} {A : Finset ℕ} {Z : Labels} {ξ : Record}
    (σ : ℕ → Fin 4) (hξ : ξ ∈ records P d v A Z) :
    let V := region P v ξ.j
    let U := eligible P v Z ξ
    let J := idle σ L d V ξ.I U
    let ok := allowed P d v A Z ξ
    0 < ShellCut.mass d V.sites U J (backward σ L d V ξ.I) ok ∧
      ∃ S, History V.sites (reverseLayers σ L d V ξ.I) d S ∧
        S 0 ⊆ U \ J ∧ Good d J ok (S d) := by
  obtain ⟨X,_,hx⟩ := mem_records.mp hξ
  dsimp only
  rw [← through_reverseLayers]
  exact positive_history (fun t _ => reverseLayers_internal _ _ _ _ _ t)
    (eligible_sub _ _ _ _) hx.1 hx

end

end Paper.DepthGeometry
