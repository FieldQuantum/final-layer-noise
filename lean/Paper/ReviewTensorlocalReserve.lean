import Paper.ReviewTensorlocalSliding

/-!
# Methods, a finite geometric sum along a concrete reveal order

Only the complete past rows are released. Future rows are counted in the
first batch and need never be visited. The bound is on the sum of hole
weights along an actual list of sites, before averaging any Born laws.
-/
set_option autoImplicit false
namespace Paper.Methods

open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.SingleSiteConcrete Paper.SlidingCost Paper.Sampler
open Paper.WholeCost
noncomputable section

variable {L d w : ℕ}

theorem along_append (f : Finset (Site L) → Site L → ℝ)
    (B : Finset (Site L)) (xs ys : List (Site L)) :
    along f B (xs ++ ys) = along f B xs + along f (B ∪ xs.toFinset) ys := by
  induction xs generalizing B with
  | nil => simp [along]
  | cons j xs ih =>
    rw [List.cons_append, along, ih, along, List.toFinset_cons, union_insert,
      insert_union, add_assoc]

theorem finite_releases (S T : Finset ℕ) (res : ℕ → Finset (Site L))
    (B C : Finset (Site L)) (f : Finset (Site L) → Site L → ℝ)
    {b r M : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hST : S ⊆ T) (hfuture : Disjoint ((T \ S).biUnion res) C)
    (hsize : ∀ j ∈ S, ((res j).card : ℝ) ≤ M)
    (hstep : ∀ R ⊆ T, ∀ (X : Finset (Site L)) (ys : List (Site L)),
      ys.Nodup → X ∪ ys.toFinset ⊆ C → Disjoint (R.biUnion res) (X ∪ ys.toFinset) →
      along f (B ∪ X) ys ≤ (ys.toFinset.card : ℝ) * (b * r ^ R.card)) :
    ∃ xs : List (Site L), xs.Nodup ∧ xs.toFinset = C ∧
      along f B xs ≤ b * (C.card * r ^ T.card + M * ∑ q ∈ range S.card, r ^ q) := by
  let seen (R : Finset ℕ) := C \ R.biUnion res
  have walk (A : Finset ℕ) (hA : A ⊆ S) :
      ∃ xs : List (Site L), xs.Nodup ∧ xs.toFinset = seen (S \ A) ∧
      along f B xs ≤ b * (C.card * r ^ T.card + M *
        ((∑ q ∈ range S.card, r ^ q) - ∑ q ∈ range (S \ A).card, r ^ q)) := by
    induction A using Finset.induction_on with
    | empty =>
      rw [sdiff_empty, sub_self, mul_zero, add_zero]
      have hdis : Disjoint (T.biUnion res) (seen S) := by
        refine disjoint_left.mpr fun x hx hseen => ?_
        obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
        by_cases hj' : j ∈ S
        · exact (mem_sdiff.mp hseen).2 (mem_biUnion.mpr ⟨j,hj',hxj⟩)
        · exact disjoint_left.mp hfuture
            (mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hj,hj'⟩,hxj⟩) (mem_sdiff.mp hseen).1
      refine ⟨(seen S).toList,nodup_toList _,toList_toFinset _,?_⟩
      have hfirst := hstep T Subset.rfl ∅ (seen S).toList (nodup_toList _)
        (by rw [empty_union,toList_toFinset]; exact sdiff_subset)
        (by rw [empty_union,toList_toFinset]; exact hdis)
      rw [union_empty,toList_toFinset] at hfirst
      have hle : ((seen S).card : ℝ) ≤ C.card := by
        exact_mod_cast card_le_card (show seen S ⊆ C from sdiff_subset)
      exact hfirst.trans ((mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
        (by ring))
    | @insert j A hj ih =>
      have hjS := hA (mem_insert_self j A)
      let R := S \ insert j A
      have hjR : j ∉ R := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
      have hset : S \ A = insert j R := by
        ext k
        by_cases hk : k = j
        · subst k
          simp [hjS,hj]
        · simp [R,hk]
      obtain ⟨xs,hxs,he,hprev⟩ := ih ((subset_insert j A).trans hA)
      rw [hset] at he hprev
      rw [card_insert_of_not_mem hjR,sum_range_succ] at hprev
      have hsub : seen (insert j R) ⊆ seen R := by
        unfold seen
        rw [biUnion_insert]
        exact sdiff_subset_sdiff Subset.rfl subset_union_right
      let ys := (seen R \ seen (insert j R)).toList
      have hys : ys.Nodup := nodup_toList _
      have hy : ys.toFinset = seen R \ seen (insert j R) := toList_toFinset _
      have hxy : xs.toFinset ∪ ys.toFinset = seen R := by
        rw [he,hy,union_sdiff_of_subset hsub]
      have hnew : ys.toFinset ⊆ res j := by
        rw [hy]
        intro x hx
        obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp hx
        obtain ⟨hxC,hxR⟩ := mem_sdiff.mp hx₁
        refine Classical.byContradiction fun hn => hx₂ ?_
        unfold seen
        rw [biUnion_insert]
        exact mem_sdiff.mpr ⟨hxC,fun h => (mem_union.mp h).elim hn hxR⟩
      refine ⟨xs ++ ys,List.nodup_append.mpr ⟨hxs,hys,?_⟩,
        by rw [List.toFinset_append,hxy],?_⟩
      · intro x hx hy'
        have hx' := List.mem_toFinset.mpr hx
        have hy'' := List.mem_toFinset.mpr hy'
        rw [he] at hx'
        rw [hy] at hy''
        exact (mem_sdiff.mp hy'').2 hx'
      · have hbound : (ys.toFinset.card : ℝ) ≤ M :=
          (Nat.cast_le.mpr (card_le_card hnew)).trans (hsize j hjS)
        have hlast := hstep R (sdiff_subset.trans hST) xs.toFinset ys hys
          (by rw [hxy]; exact sdiff_subset) (by rw [hxy]; exact Finset.disjoint_sdiff)
        rw [along_append]
        refine (add_le_add hprev
          (hlast.trans (mul_le_mul_of_nonneg_right hbound (by positivity)))).trans_eq ?_
        change _ = b * (C.card * r ^ T.card + M *
          ((∑ q ∈ range S.card, r ^ q) - ∑ q ∈ range R.card, r ^ q))
        ring
  simpa [seen] using walk S Subset.rfl

/-- The geometric factor in the Methods display is realized by a list
containing exactly the sites still observed in the old region. -/
theorem finite_reserve_sum (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d)
    (T C : Finset (Site L)) (i : Site L) (P Q : Labels)
    (hC : C ⊆ oldRegion L d w (blockOf L d i).1)
    (hP : Holes d (insert i (blockWindow T d w i ∪ C)) P Prod.fst)
    (hQ : Holes d (insert i (blockWindow T d w i ∪ C)) Q Prod.snd) :
    ∃ xs : List (Site L), xs.Nodup ∧ xs.toFinset = C ∧
      along (holeCost d i) (blockWindow T d w i) xs ≤
        discount^(P.card + Q.card) *
          (sites L * discount^(outsideRows L d w (blockOf L d i).1).card +
            (side d : ℝ)^2 * ∑ q ∈ range (pastRows L d w (blockOf L d i).1).card,
              discount^q) := by
  let k := (blockOf L d i).1
  let S := pastRows L d w k
  let O := outsideRows L d w k
  have hf : Disjoint ((O \ S).biUnion (reserve L d)) C := by
    refine disjoint_left.mpr fun x hx hxc => ?_
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
    have hj' := (mem_union.mp (mem_sdiff.mp hj).1).resolve_left (mem_sdiff.mp hj).2
    have hjf : k < j := (mem_Ico.mp hj').1
    exact disjoint_left.mp (future_disjoint hd hN T w i hjf 0) hxj
      (mem_insert_of_mem (mem_union_right _ (hC hxc)))
  have h := finite_releases S O (reserve L d) (blockWindow T d w i) C (holeCost d i)
    (pow_nonneg discount_pos.le (P.card + Q.card)) discount_pos.le subset_union_left hf
    (M := (side d : ℝ)^2) (fun j _ => by exact_mod_cast blockSites_card_le hd hN (j,0))
  have hstep : ∀ R ⊆ O, ∀ (X : Finset (Site L)) (ys : List (Site L)),
      ys.Nodup → X ∪ ys.toFinset ⊆ C → Disjoint (R.biUnion (reserve L d)) (X ∪ ys.toFinset) →
      along (holeCost d i) (blockWindow T d w i ∪ X) ys ≤
        (ys.toFinset.card : ℝ) * (discount^(P.card + Q.card) * discount ^ R.card) := by
    intro R hR X ys hys hsub hdis
    obtain ⟨A,hcard,hA⟩ := reserve_holes hd hN (blockWindow_strip hd hN T w i) hR hdis
    have hsub' := insert_subset_insert i
      (union_subset_union (Subset.rfl (s := blockWindow T d w i)) hsub)
    rw [← union_assoc] at hsub' hA
    rw [← hcard]
    exact holeCost_order hys (hP.mono hsub') (hQ.mono hsub') hA
  obtain ⟨xs,hxs,he,hb⟩ := h hstep
  have hcard : (C.card : ℝ) ≤ sites L := by
    have hs : C.card ≤ L^2 := by simpa [Site, sq] using card_le_univ C
    exact_mod_cast hs
  refine ⟨xs,hxs,he,hb.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl)
    (pow_nonneg discount_pos.le _))⟩
  exact mul_le_mul_of_nonneg_right hcard (pow_nonneg discount_pos.le _)

end
end Paper.Methods
