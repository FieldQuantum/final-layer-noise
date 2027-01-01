import Paper.DepthCountSquares

/-!
# Counting normal returns to an axis

When tangent steps are allowed, extending by the two tangent directions
on the axis omits one reversal for a path already ending tangentially.
Both steps have zero area there.
-/
set_option autoImplicit false

namespace Paper.DepthCount.Walk.Pack
open Kernel Finset Dir

def tangentLast : Path → Bool
  | east :: _ | west :: _ => true
  | _ => false

def tangentSet (P : Mode) (m : ℕ) := (axis P m).filter fun w => tangentLast w = true

def normalSet (P : Mode) (m : ℕ) := (axis P m).filter fun w => normalLast w = true

def tanTerm (w : Path) : ℚ :=
  if tangentLast w then atRow 1 1 Z 0 w else 0

private theorem tangent_east (w : Path) : tanTerm (east :: w) = atRow 1 1 Z 0 w := by
  simp only [tanTerm,tangentLast,if_true,atRow,y,amp_east 1 1 Z_ne]
  split <;> simp_all

private theorem tangent_west (w : Path) : tanTerm (west :: w) = atRow 1 1 Z 0 w := by
  simp only [tanTerm,tangentLast,if_true,atRow,y,amp_west 1 1 Z_ne]
  split <;> simp_all

private theorem tangent_back (w : Path) (d : Dir) :
    tanTerm (opp d :: d :: w) = tanTerm (d :: w) := by
  cases d with
  | east =>
    rw [opp,tangent_west]
    exact (show tanTerm (east::w) = atRow 1 1 Z 0 (east::w) by rfl).symm
  | west =>
    rw [opp,tangent_east]
    exact (show tanTerm (west::w) = atRow 1 1 Z 0 (west::w) by rfl).symm
  | north => rfl
  | south => rfl

private theorem tangent_full (P : Mode) (w : Path) :
    full P w tanTerm = (if P.tangential 0 then 2 else 0) * atRow 1 1 Z 0 w := by
  have hn : tanTerm (north :: w) = 0 := rfl
  have hs : tanTerm (south :: w) = 0 := rfl
  rw [full,hn,hs,tangent_east,tangent_west]
  by_cases h : y w = 0
  · rw [h]
    split <;> simp [two_mul]
  · simp [atRow,h]

theorem tangent_step (P : Mode) (m : ℕ) :
    mass P (m+1) tanTerm + mass P m tanTerm =
      (if P.tangential 0 then 2 else 0) * R P 1 1 Z m 0 := by
  rw [mass_succ,← mass_add,R,← mass_mul]
  apply mass_congr
  intro w hw
  rw [← tangent_full]
  cases w with
  | nil => rw [branch_nil]; exact add_zero _
  | cons d w =>
    cases m with
    | zero => simp [paths] at hw
    | succ m => rw [branch_back (mem_paths.mp hw).2.1,tangent_back]

theorem axis_bound {P : Mode} {m : ℕ} {w : Path} (hw : w ∈ axis P m) :
    (area w).natAbs ≤ offset m :=
  area_offset (List.mem_toFinset.mp (mem_filter.mp hw).1)

theorem row_integral (P : Mode) (m : ℕ) :
    row P 1 1 m 0 = integral 1 1 (offset m) (axis P m) := by
  apply Nat.cast_injective (R := ℚ)
  rw [row_rat,integral_rat (fun _ h => axis_bound h),axis_rat]

theorem tangent_integral_rat (P : Mode) (m : ℕ) :
    (integral 1 1 (offset m) (tangentSet P m) : ℚ) =
      Z^offset m * mass P m tanTerm := by
  rw [integral_rat (S := tangentSet P m) (fun _ h => axis_bound (mem_filter.mp h).1),tangentSet,
    axis,Finset.sum_filter,Finset.sum_filter,List.sum_toFinset _ (paths_nodup P m)]
  congr 1
  unfold mass
  congr 1
  apply List.map_congr_left
  intro w _
  unfold tanTerm atRow
  split_ifs <;> rfl

theorem tangent_eq (P : Mode) (m : ℕ) :
    tangent P m = integral 1 1 (offset m) (tangentSet P m) := by
  induction m with
  | zero =>
    simp [tangent,tangentSet,axis,paths,tangentLast,integral,Finset.sum_filter]
  | succ m ih =>
    rw [tangent,ih]
    have h := tangent_step P m
    split
    next ht =>
      rw [if_pos ht] at h
      have hsub : integral 1 1 (offset m) (tangentSet P m) ≤ 2*row P 1 1 m 0 := by
        rw [row_integral]
        apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      apply Nat.cast_injective (R := ℚ)
      rw [left_eq,Nat.cast_sub hsub,Nat.cast_mul,Nat.cast_ofNat,row_rat,
        tangent_integral_rat,tangent_integral_rat]
      have hs : Z^offset m * Z^(offset (m+1)-offset m) = Z^offset (m+1) := by
        rw [← pow_add,Nat.add_sub_of_le (offset_mono (Nat.le_succ _))]
      rw [← hs]
      rw [show mass P (m+1) tanTerm = 2*R P 1 1 Z m 0 - mass P m tanTerm by
            linarith only [h]]
      ring
    next ht =>
      have h₀ (n : ℕ) : 0 ≤ mass P n tanTerm := by
        unfold mass
        apply List.sum_nonneg
        intro x hx
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
        unfold tanTerm atRow amp
        split_ifs <;> first | exact le_rfl |
          exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg Z_pos.le _)
      rw [if_neg ht] at h
      have hz : mass P (m+1) tanTerm = 0 := by
        linarith only [h,h₀ m,h₀ (m+1)]
      apply Nat.cast_injective (R := ℚ)
      rw [tangent_integral_rat,hz,mul_zero,Nat.cast_zero]

theorem arc_integral (P : Mode) (m : ℕ) (hm : 0 < m) :
    arc P m = integral 1 1 (offset m) (normalSet P m) := by
  have he : integral 1 1 (offset m) (axis P m) =
      integral 1 1 (offset m) (normalSet P m) + integral 1 1 (offset m) (tangentSet P m) := by
    unfold integral normalSet tangentSet
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    cases w with
    | nil =>
      have hh := length_path (List.mem_toFinset.mp (mem_filter.mp hw).1)
      simp at hh
      omega
    | cons d w => cases d <;> simp [tangentLast,normalLast]
  rw [arc,row_integral,tangent_eq,he,Nat.add_sub_cancel]

end Paper.DepthCount.Walk.Pack
