import Paper.RouteEstimatesRectangle

/-!
# SM S10. One-bit prediction changes for a fixed rectangle and mask

The event is prediction of one. The history comes from a true retained
record. Neither the target value nor a later bit enters either prediction.
The choice at a zero-mass history is immaterial. The target contributes
zero when it is lost.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rectangle

open Finset Paper.Sampler Paper.ObservableMean Paper.Empirical
open Paper.Empirical.Patch
open FinalLayer (tv bit)
noncomputable section

variable {r c : ℕ}

abbrev Law (r c : ℕ) := (Cell r c → Bool) → ℝ

theorem predict_one (P : Law r c) (A : Finset (Cell r c)) (i : Cell r c)
    (x : Cell r c → Bool) :
    condBitOn P A i x true =
      if marginalOn P A x = 0 then 1/2
      else (∑ y ∈ univ.filter (fun y => agreeOn A x y ∧ y i = true), P y) / marginalOn P A x := by
  have hs : (∑ y ∈ univ.filter (fun y => agreeOn A x y ∧ y i = false), P y) +
      (∑ y ∈ univ.filter (fun y => agreeOn A x y ∧ y i = true), P y) = marginalOn P A x := by
    rw [← sum_union]
    · apply sum_congr _ fun _ _ => rfl
      ext y
      cases hy : y i <;> simp [hy]
    · rw [disjoint_left]
      intro y hy hz
      exact Bool.false_ne_true ((mem_filter.mp hy).2.2.symm.trans (mem_filter.mp hz).2.2)
  simp only [condBitOn,bit,ite_true,condFalseOn]
  split_ifs with h
  · norm_num
  · apply sub_eq_iff_eq_add.mpr
    rw [← add_div,add_comm,hs,div_self h]

theorem history_positive {P : Law r c} (hp : ∀ x, 0 ≤ P x)
    {x : Cell r c → Bool} (hx : 0 < P x) (A : Finset (Cell r c)) : 0 < marginalOn P A x :=
  hx.trans_le (single_le_sum (f := P) (fun y _ => hp y)
    (mem_filter.mpr ⟨mem_univ x,fun _ _ => rfl⟩))

def changeAt (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c)
    (x : Cell r c → Bool) : ℝ :=
  if i ∈ retained S then
    |condBitOn P (recent S w i ∪ old S w i) i x true - condBitOn P (recent S w i) i x true|
  else 0

def delta (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) : ℝ :=
  mean (marginalDist P (retained S)) fun z => changeAt P S w i (pad (retained S) z)

theorem only_past (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c)
    {x y : Cell r c → Bool} (h : agreeOn (before S i) x y) :
    changeAt P S w i x = changeAt P S w i y := by
  have hr : agreeOn (recent S w i) x y := fun j hj => h j (mem_filter.mp hj).1
  rw [changeAt,changeAt,history,condBitOn_congr h,condBitOn_congr hr]

theorem missing (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) {i : Cell r c}
    (hi : i ∈ S) : delta P S w i = 0 := by
  simp [delta,mean,changeAt,retained,hi]

/-- One ideal record can be projected for many different masks. -/
theorem ideal_record (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) :
    delta P S w i = mean P (changeAt P S w i) := by
  rw [delta,marginal_mean]
  refine congrArg (mean P) (funext fun x => (only_past P S w i ?_).symm)
  intro j hj
  simp [pad,Sampler.restrict,(mem_filter.mp hj).1]

theorem change_range {P : Law r c} (hp : ∀ x, 0 ≤ P x)
    (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) (x : Cell r c → Bool) :
    changeAt P S w i x ∈ Set.Icc (0:ℝ) 1 := by
  unfold changeAt
  split
  · have h₁ := condFalseOn_bounds hp (recent S w i ∪ old S w i) i x
    have h₂ := condFalseOn_bounds hp (recent S w i) i x
    refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
    simp only [condBitOn,bit,ite_true]
    constructor <;> linarith
  · exact ⟨le_rfl,zero_le_one⟩

theorem delta_range {P : Law r c} (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1)
    (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) :
    delta P S w i ∈ Set.Icc (0:ℝ) 1 := by
  rw [ideal_record]
  exact ⟨sum_nonneg fun x _ => mul_nonneg (hp x) (change_range hp S w i x).1,
    (sum_le_sum fun x _ => mul_le_of_le_one_right (hp x) (change_range hp S w i x).2).trans
      sp.le⟩

theorem delta_placed (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) :
    delta P S w i = bitError (embedded embed P) ((retained S).map embed) w (embed i) := by
  have hi : embed i ∈ (retained S).map embed ↔ i ∈ retained S := mem_map' embed
  by_cases h : i ∈ retained S
  · rw [delta,bitError,if_pos (hi.mpr h),mean,mean,← Equiv.sum_comp (relabel embed (retained S))
      (fun z => marginalDist (embedded embed P) ((retained S).map embed) z *
        |condBitOn (embedded embed P) ((retained S).map embed ∩ pastOf (embed i)) (embed i)
          (pad ((retained S).map embed) z) true -
        condBitOn (embedded embed P) (retainedWindow ((retained S).map embed) w (embed i)) (embed i)
          (pad ((retained S).map embed) z) true|)]
    refine sum_congr rfl fun z _ => ?_
    rw [changeAt,if_pos h,history,embedded_marginal,← before_map,← recent_map,
      conditional_embed,conditional_embed,pad_relabel]
  · simp [delta,changeAt,h,mean,bitError,hi]

theorem delta_half (P : Law r c) (S : Finset (Cell r c)) (w : ℕ) (i : Cell r c) :
    delta P S w i =
      deltaSite (embedded embed P) ((retained S).map embed) w (embed i) / 2 := by
  rw [delta_placed,bit_error_eq]

theorem retained_tv {P : Law r c} (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1)
    (S : Finset (Cell r c)) (w : ℕ) :
    tv (marginalDist P (retained S)) (proposal P embed (retained S) w) ≤
      ∑ i ∈ retained S, delta P S w i := by
  have h := row_tv_bit_bound (embedded_nonneg embed hp) (embedded_sum embed sp)
    ((retained S).map embed) w
  rw [tv,← Equiv.sum_comp (relabel embed (retained S)),sum_map] at h
  simp_rw [embedded_marginal,← proposal_eq,← delta_placed] at h
  exact h

end
end Paper.RouteEstimates.Rectangle
