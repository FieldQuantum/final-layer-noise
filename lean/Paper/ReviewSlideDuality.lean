import Paper.ReviewSlideEvents

/-!
# The exact dual evaluation and normalization on a growing active region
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

/-- Inactive spins outside the measured set contribute one half per black label. -/
theorem output_overlap {V U S : Labels} (hu : U ⊆ V) (hs : S ⊆ V) :
    ∑ Y ∈ V.powerset, seedPts V U Y * overlap V Y S = (1/2:ℝ)^(S \ U).card := by
  rw [← sum_subset (powerset_mono.mpr hu)]
  · calc
      _ = ∑ Y ∈ U.powerset, (2/3:ℝ)^U.card * overlap U S Y * (1/2:ℝ)^(S \ U).card := by
        refine sum_congr rfl fun Y hy => ?_
        have hu' := mem_powerset.mp hy
        have hs' : S \ U ⊆ V \ U := sdiff_subset_sdiff hs Subset.rfl
        have hsplit : overlap V Y S = overlap U Y S * overlap (V \ U) Y S := by
          unfold overlap
          rw [← prod_union disjoint_sdiff,union_sdiff_of_subset hu]
        have hval : overlap (V \ U) Y S = (1/2:ℝ)^(S \ U).card := by
          unfold overlap
          rw [← prod_subset hs']
          · exact (prod_congr rfl fun x hx => by
              have h := mem_sdiff.mp hx
              exact if_neg (fun he => h.2 (hu' (he.mp h.1)))).trans (prod_const _)
          intro x hx hn
          have h := (mem_sdiff.mp hx).2
          exact if_pos (iff_of_false (fun h' => hn (mem_sdiff.mpr ⟨h',h⟩)) (fun h' => h (hu' h')))
        rw [seedPts,if_pos hu',inter_eq_left.mpr hu,hsplit,hval,overlap_symm U Y S,mul_assoc]
      _ = _ := by rw [← sum_mul,sum_seed_overlap_eq_one,one_mul]
  intro Y _ hn
  rw [seedPts,if_neg (fun h => hn (mem_powerset.mpr h)),zero_mul]

/-- Physical input twirl coefficients in the normalized convention. -/
def forwardCoeff (V : Labels) (es : List Edge) :=
  flowList V es (fun _ => (2/3:ℝ)^V.card)

theorem start_mass (V : Labels) :
    ∑ S ∈ V.powerset, forwardCoeff V [] S = (4/3:ℝ)^V.card := by
  simp only [forwardCoeff,flowList,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,← mul_pow]
  norm_num

theorem seed_mass {U V : Labels} (hu : U ⊆ V) :
    ∑ S ∈ V.powerset, seedPts V U S = (4/3:ℝ)^U.card := by
  rw [← sum_subset (powerset_mono.mpr hu),← start_mass]
  · exact sum_congr rfl fun S hs => by
      rw [seedPts,if_pos (mem_powerset.mp hs),inter_eq_left.mpr hu]
      rfl
  intro S _ hn
  rw [seedPts,if_neg (fun h => hn (mem_powerset.mpr h))]

theorem duality {V U : Labels} (hu : U ⊆ V) (es : List Edge)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) :
    ∑ Y ∈ V.powerset, flowList V es.reverse (seedPts V U) Y =
      ∑ S ∈ V.powerset, forwardCoeff V es S * (1/2:ℝ)^(S \ U).card := by
  have h := flowList_duality es he (fun _ => (2/3:ℝ)^V.card) (seedPts V U)
  simp only [sum_seed_overlap_eq_one,mul_one] at h
  rw [←h]
  exact sum_congr rfl fun S hs => by rw [output_overlap hu (mem_powerset.mp hs)]; rfl

theorem duality_le {V U : Labels} (hu : U ⊆ V) (es : List Edge)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) :
    ∑ Y ∈ V.powerset, flowList V es.reverse (seedPts V U) Y ≤
      ∑ S ∈ V.powerset, forwardCoeff V es S := by
  rw [duality hu es he]
  exact sum_le_sum fun S hs => mul_le_of_le_one_right
    (flowList_nonneg es (fun _ _ => by positivity) S hs)
    (pow_le_one₀ (by norm_num) (by norm_num))

theorem list_labels (V : Labels) : V.toList.toFinset = V := by ext; simp

theorem grow_generated (V : Labels) :
    Generated V (fun f => grow V.toList f ∅) := by
  have h := generated_grow Generated.start V.toList V.nodup_toList (by simp)
  simpa only [empty_union,list_labels] using h

theorem forward_test {V : Labels} (es : List Edge)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) (f : TestFn) :
    ∑ S ∈ V.powerset, forwardCoeff V es S * f S = grow V.toList (evalList es f) ∅ := by
  rw [forwardCoeff,grow_toList_eq_sum,flowList_adjoint es (fun e h => ⟨(he e h).1,(he e h).2.1⟩)]

theorem forward_purity {V : Labels} (es : List Edge)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) (Y : Labels) (hy : Y ⊆ V) :
    (∑ S ∈ V.powerset, forwardCoeff V es S * (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card) ≤ 1 := by
  have h := gen_trace (generated_evalList (grow_generated V) es he) Y
  rw [← forward_test es he] at h
  exact le_trans (sum_congr rfl fun S hs => by
    rw [overlap_dist V S Y (mem_powerset.mp hs) hy]).le h

theorem forward_cap {V : Labels} (es : List Edge)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 ≠ e.2) :
    ∀ S ∈ V.powerset, 0 ≤ forwardCoeff V es S ∧ forwardCoeff V es S ≤ 1 :=
  coefficient_cap V.powerset (forwardCoeff V es)
    (fun S Y => (1/2:ℝ)^((S \ Y) ∪ (Y \ S)).card)
    (flowList_nonneg es (fun _ _ => by positivity))
    (fun _ _ _ _ => by positivity) (by intro Y _; simp)
    (fun Y h => forward_purity es he Y (mem_powerset.mp h))

/-- New sites can be introduced just before the first gate in which they participate. -/
theorem delayed {V W : Labels} (hs : V ⊆ W) (es fs : List Edge)
    (he : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V) (f : TestFn) :
    grow W.toList (evalList (es ++ fs) f) ∅ =
      grow V.toList (evalList es (grow (W \ V).toList (evalList fs f))) ∅ := by
  have hn : (V.toList ++ (W \ V).toList).Nodup := by
    rw [List.nodup_append]
    refine ⟨V.nodup_toList,nodup_toList _,fun x hx hy => ?_⟩
    exact (mem_sdiff.mp (mem_toList.mp hy)).2 (mem_toList.mp hx)
  have heq : W.toList.toFinset = (V.toList ++ (W \ V).toList).toFinset := by
    rw [List.toFinset_append,list_labels,list_labels,list_labels,union_sdiff_of_subset hs]
  have hd : ∀ x ∈ (W \ V).toList, ∀ e ∈ es, x ≠ e.1 ∧ x ≠ e.2 := by
    intro x hx e he'
    have h := (mem_sdiff.mp (mem_toList.mp hx)).2
    exact ⟨fun heq => h (heq ▸ (he e he').1),fun heq => h (heq ▸ (he e he').2)⟩
  rw [grow_nodup_congr W.nodup_toList hn heq _ ∅ (by simp),grow_append,evalList_append,
    show grow (W \ V).toList (evalList es (evalList fs f)) =
      evalList es (grow (W \ V).toList (evalList fs f)) from
      funext (grow_comm_evalList hd (evalList fs f))]

end
end Paper.ReviewSlide
