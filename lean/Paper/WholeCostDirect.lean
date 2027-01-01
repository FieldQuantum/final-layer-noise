import Paper.WholeCostSequence
import Paper.WholeCostDistance
import Paper.WholeCostSum

/-!
# Direct summation of the physical terms in SM S4

This version follows the manuscript's distance-shell argument and keeps a
fixed reveal order in each batch. It gives a separate bound on each sum,
even when the distance term is larger than the maximum possible spin shift.
-/
set_option autoImplicit false
namespace Paper.WholeCost

open Finset Real
open FinalLayer hiding side
open Paper.Circuit Paper.CoarseGrid Paper.BandGeometry Paper.BandClosure
open Paper.BlockOrder Paper.SingleSiteConcrete Paper.SlidingCost

noncomputable section

variable {L d w : ℕ} {B C X Y : Finset (Site L)} {i : Site L}
  {P Q : Labels} {R : Finset ℕ}

def distanceSum (d : ℕ) (i : Site L) (Y : Finset (Site L)) : ℝ :=
  16 * exp 1 * (N_of_Ld L d:ℝ)^2 * ∑ j ∈ Y, exp (-(blockRadius d i j:ℝ))

theorem direct_batch (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (hp : UnreadPair d)
    (hi : i ∉ B)
    (hB : ∀ x ∈ insert i B, rowStart L d (blockOf L d i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart L d ((blockOf L d i).1 + 1))
    (hC : C ⊆ oldRegion L d w (blockOf L d i).1)
    (hP : Holes d (insert i (B ∪ C)) P Prod.fst)
    (hQ : Holes d (insert i (B ∪ C)) Q Prod.snd)
    (hR : R ⊆ outsideRows L d w (blockOf L d i).1)
    (hXY : X ⊆ Y) (hYC : Y ⊆ C) (hRY : Disjoint (R.biUnion (reserve L d)) Y) :
    meanResidual L d B Y i - distanceSum d i Y ≤
      meanResidual L d B X i - distanceSum d i X +
      ((Y \ X).card : ℝ) * (16 * exp 1 * discount^(P.card + Q.card) * discount^R.card) := by
  obtain ⟨A,hcard,hA⟩ := reserve_holes hd hN hB hR hRY
  have hBY : Disjoint B Y := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact not_lt_of_ge (hB x (mem_insert_of_mem hx)).1 (mem_filter.mp (hC (hYC hy))).2
  have hiY : i ∉ Y := fun hy => not_mem_oldRegion hd hN w i (hC (hYC hy))
  have hiX : i ∉ B ∪ X := fun h => (mem_union.mp h).elim hi (fun hx => hiY (hXY hx))
  have hdiff : Disjoint B (Y \ X) := hBY.mono_right sdiff_subset
  have hsum := meanResidual_union_le_add (d := d) i (hBY.mono_right hXY) hdiff
    Finset.disjoint_sdiff
  rw [union_sdiff_of_subset hXY] at hsum
  let xs := (Y \ X).toList
  have hx : xs.Nodup := nodup_toList _
  have he : xs.toFinset = Y \ X := toList_toFinset _
  have hdx : Disjoint (B ∪ X) xs.toFinset := by
    rw [he,disjoint_union_left]
    exact ⟨hdiff,Finset.disjoint_sdiff⟩
  have hi' : i ∉ xs.toFinset := by rw [he]; exact fun h => hiY (mem_sdiff.mp h).1
  have hxx : insert i ((B ∪ X) ∪ xs.toFinset) = insert i (B ∪ Y) := by
    rw [he,union_assoc,union_sdiff_of_subset hXY]
  have hsub : insert i (B ∪ Y) ⊆ insert i (B ∪ C) :=
    insert_subset_insert i (union_subset_union Subset.rfl hYC)
  have horder := (any_order d i hx hdx).trans (unread_order hp hN hiX hx hdx hi')
  have hcost := holeCost_order (B := B ∪ X) (i := i) (P := P) (Q := Q) (R := A) hx
    (by rw [hxx]; exact hP.mono hsub) (by rw [hxx]; exact hQ.mono hsub) (by rwa [hxx])
  have htot := horder.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcost) (by positivity))
  rw [he,hcard,sum_sdiff_eq_sub hXY] at htot
  unfold distanceSum
  linarith only [hsum,htot]

theorem direct_sum (hd : 1 ≤ d) (hN : 1 ≤ N_of_Ld L d) (hp : UnreadPair d)
    (hi : i ∉ B)
    (hB : ∀ x ∈ insert i B, rowStart L d (blockOf L d i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart L d ((blockOf L d i).1 + 1))
    (hC : C ⊆ oldRegion L d w (blockOf L d i).1)
    (hP : Holes d (insert i (B ∪ C)) P Prod.fst)
    (hQ : Holes d (insert i (B ∪ C)) Q Prod.snd) :
    meanResidual L d B C i ≤ distanceSum d i C +
      16 * exp 1 * discount^(P.card + Q.card) *
        ((C.card : ℝ) * discount^(outsideRows L d w (blockOf L d i).1).card +
          (side d : ℝ)^2 / (1-discount)) := by
  have h := reserve_telescope (outsideRows L d w (blockOf L d i).1) (reserve L d) C
    (fun Y => meanResidual L d B Y i - distanceSum d i Y)
    (a := 0) (b := 16 * exp 1 * discount^(P.card + Q.card))
    (by have := discount_pos; positivity) discount_pos.le discount_lt_one
    (sq_nonneg (side d:ℝ)) (fun j _ => by exact_mod_cast blockSites_card_le hd hN (j,0))
    (by simp [distanceSum, meanResidual_empty])
    (fun R hR X Y hXY hYC hRY => by
      rw [zero_add]
      exact direct_batch hd hN hp hi hB hC hP hQ hR hXY hYC hRY)
  rw [mul_zero,zero_add] at h
  exact sub_le_iff_le_add'.mp h

def distanceCoefficient (d : ℕ) : ℝ :=
  16*exp 1 * (8*exp 1) * (exp (-rate d)/(1-exp (-rate d))^2)

def reserveCoefficient (d : ℕ) : ℝ :=
  16*exp 1 * ((12*(side d:ℝ))^2 + (side d:ℝ)^2/(1-discount))

theorem direct_whole_at (hd : 1 ≤ d) (hp : UnreadPair d)
    (hw : 4*w ≤ L) (hbig : 12*side d ≤ L) (hi : i ∉ B)
    (hB : ∀ x ∈ insert i B, rowStart L d (blockOf L d i).1 - w ≤ x.1.val ∧
      x.1.val < rowStart L d ((blockOf L d i).1 + 1))
    (hC : C ⊆ oldRegion L d w (blockOf L d i).1)
    (hP : Holes d (insert i (B ∪ C)) P Prod.fst)
    (hQ : Holes d (insert i (B ∪ C)) Q Prod.snd) :
    meanResidual L d B C i ≤
      distanceCoefficient d * (sites L * exp (-rate d*w)) +
      reserveCoefficient d * exp (-(1:ℝ)/3 * ((P.card:ℝ) + Q.card)) := by
  have hN := grid_nonempty hd hbig
  have hk := (grid_mem.mp (blockOf_in_grid hd hN i)).1
  have hgap (j : Site L) (hj : j ∈ C) : w < radius i j :=
    lt_of_lt_of_le (oldRegion_gap hd hN (hC hj)) (le_max_left _ _)
  have hsites : (C.card : ℝ) ≤ sites L := by
    have hs : C.card ≤ L^2 := by simpa [Site, sq] using card_le_univ C
    exact_mod_cast hs
  have hsize : (N_of_Ld L d : ℝ)^2 ≤ sites L := by
    rw [sites,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show N_of_Ld L d ≤ L from Nat.div_le_self _ _)) 2
  refine (direct_sum hd hN hp hi hB hC hP hQ).trans (add_le_add ?_ ?_)
  · have hs := distance_tail hd hN i C hgap
    unfold distanceSum distanceCoefficient
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsize (by positivity)) hs
      (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)).trans_eq (by ring)
  · have hv := discount_pos
    have hres := (mul_le_mul_of_nonneg_right hsites (pow_nonneg hv.le _)).trans
      (reserve_tail hd hk hw hbig)
    refine (mul_le_mul_of_nonneg_left (add_le_add hres le_rfl) (by positivity)).trans_eq ?_
    rw [discount_pow,Nat.cast_add,reserveCoefficient]
    ring

/-- Whole-block bound obtained by the direct distance and reserve sums. -/
theorem direct_whole :
    ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ L w : ℕ, 4*w ≤ L → 12*side d ≤ L →
      ∀ (T C : Finset (Site L)) (i : Site L) (P Q : Labels),
      C ⊆ oldRegion L d w (blockOf L d i).1 →
      Holes d (insert i (blockWindow T d w i ∪ C)) P Prod.fst →
      Holes d (insert i (blockWindow T d w i ∪ C)) Q Prod.snd →
      meanResidual L d (blockWindow T d w i) C i ≤
        distanceCoefficient d * (sites L * exp (-rate d*w)) +
        reserveCoefficient d * exp (-(1:ℝ)/3 * ((P.card:ℝ) + Q.card)) := by
  obtain ⟨d₀,hd₀,hh⟩ := unread_pair
  refine ⟨d₀,hd₀,?_⟩
  intro d hd L w hw hbig T C i P Q hC hP hQ
  have hd' : 1 ≤ d := by omega
  have hN := grid_nonempty hd' hbig
  exact direct_whole_at hd' (hh d hd) hw hbig (not_mem_blockWindow hd' hN T w i)
    (blockWindow_strip hd' hN T w i) hC hP hQ

end
end Paper.WholeCost
