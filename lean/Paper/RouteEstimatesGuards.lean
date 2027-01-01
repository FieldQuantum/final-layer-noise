import Paper.RouteEstimatesRare

/-!
# SM S10. Effect of two denominator guards in exact arithmetic

The depth-eight evaluation divides a joint mass by a denominator
bounded below by a fixed floor. The depth-six readout is computed
from a conditional last-row distribution and replaces predictions
with 1/2 at small within-row prefix mass. These are estimates for the
final formulas on exact joint masses. They do not bound roundoff or
error in computing the input masses.
-/

set_option autoImplicit false
namespace Paper.RouteEstimates.Rectangle

open Finset Paper.Sampler Paper.ObservableMean
noncomputable section

variable {r c : ℕ} {P : Law r c} {ε : ℝ}

def ones (P : Law r c) (H : Finset (Cell r c)) (i : Cell r c) (x : Cell r c → Bool) :=
  ∑ y ∈ univ.filter (fun y => agreeOn H x y ∧ y i = true), P y

def absoluteFloor (ε : ℝ) (P : Law r c) (H : Finset (Cell r c)) (i : Cell r c)
    (x : Cell r c → Bool) := ones P H i x / max ε (marginalOn P H x)

theorem absolute_range (hp : ∀ x, 0 ≤ P x) (hε : 0 < ε) (H : Finset (Cell r c))
    (i : Cell r c) (x : Cell r c → Bool) :
    absoluteFloor ε P H i x ∈ Set.Icc (0:ℝ) 1 := by
  have hd : 0 < max ε (marginalOn P H x) := hε.trans_le (le_max_left _ _)
  refine ⟨div_nonneg (sum_nonneg fun y _ => hp y) hd.le,(div_le_one hd).mpr ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  exact sum_le_sum_of_subset_of_nonneg (fun y h =>
    mem_filter.mpr ⟨mem_univ y,(mem_filter.mp h).2.1⟩) (fun y _ _ => hp y)

theorem absolute_error (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1) (hε : 0 < ε)
    (H : Finset (Cell r c)) (i : Cell r c) :
    mean P (fun x => |absoluteFloor ε P H i x - condBitOn P H i x true|) ≤
      (2:ℝ)^H.card * ε := by
  have ha (x : Cell r c → Bool)
      (h : ε * marginalOn P ∅ x < marginalOn P (∅ ∪ H) x) :
      absoluteFloor ε P H i x = condBitOn P (∅ ∪ H) i x true := by
    have he : marginalOn P ∅ x = 1 := by
      have hs : univ.filter (agreeOn ∅ x) = univ := by ext y; simp [agreeOn]
      rw [marginalOn,hs,sp]
    rw [he,mul_one,empty_union] at h
    rw [empty_union,predict_one,if_neg (hε.trans h).ne',absoluteFloor,max_eq_right h.le]
    rfl
  simpa only [empty_union] using
    guarded_prediction hp sp hε.le ∅ H i _ (absolute_range hp hε H i) ha

def earlier (H : Finset (Cell r c)) (i : Cell r c) := H.filter fun j => j.1 ≠ i.1

def sameRow (H : Finset (Cell r c)) (i : Cell r c) := H.filter fun j => j.1 = i.1

theorem split_row (H : Finset (Cell r c)) (i : Cell r c) :
    earlier H i ∪ sameRow H i = H := by
  ext j
  simp only [earlier,sameRow,mem_union,mem_filter]
  tauto

theorem same_card (H : Finset (Cell r c)) (i : Cell r c) : (sameRow H i).card ≤ c := by
  refine le_trans (b := (univ : Finset (Fin c)).card) ?_ (by simp)
  refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
  exact fun _ hx _ hy he =>
    Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

def relativeFloor (ε : ℝ) (P : Law r c) (H : Finset (Cell r c)) (i : Cell r c)
    (x : Cell r c → Bool) : ℝ :=
  if ε < marginalOn P H x / marginalOn P (earlier H i) x then
    condBitOn P H i x true else 1/2

/-- Dividing the two conditional last-row masses cancels the mass of
the preceding rows whenever the guard accepts the ratio. -/
theorem relative_ratio (P : Law r c) (hε : 0 ≤ ε) (H : Finset (Cell r c))
    (i : Cell r c) (x : Cell r c → Bool) :
    let a := marginalOn P (earlier H i) x
    let b := marginalOn P H x / a
    relativeFloor ε P H i x = if ε < b then (ones P H i x / a) / b else 1/2 := by
  intro a b
  unfold relativeFloor
  by_cases h : ε < b
  · have ha : a ≠ 0 := fun he => by
      have hh := hε.trans_lt h
      simp [b,he] at hh
    have hd : marginalOn P H x ≠ 0 := fun he => by
      have hh := hε.trans_lt h
      simp [b,he] at hh
    rw [if_pos h,if_pos h,predict_one,if_neg hd]
    exact (div_div_div_cancel_right₀ ha (ones P H i x) (marginalOn P H x)).symm
  · rw [if_neg h,if_neg h]

theorem relative_range (hp : ∀ x, 0 ≤ P x) (ε : ℝ)
    (H : Finset (Cell r c)) (i : Cell r c) (x : Cell r c → Bool) :
    relativeFloor ε P H i x ∈ Set.Icc (0:ℝ) 1 := by
  unfold relativeFloor
  split
  · have h := condFalseOn_bounds hp H i x
    simp only [Set.mem_Icc,condBitOn,FinalLayer.bit,ite_true]
    constructor <;> linarith
  · norm_num

theorem relative_error (hp : ∀ x, 0 ≤ P x) (sp : ∑ x, P x = 1) (hε : 0 ≤ ε)
    (H : Finset (Cell r c)) (i : Cell r c) :
    mean P (fun x => |relativeFloor ε P H i x - condBitOn P H i x true|) ≤
      (2:ℝ)^c * ε := by
  have ha (x : Cell r c → Bool)
      (h : ε * marginalOn P (earlier H i) x < marginalOn P (earlier H i ∪ sameRow H i) x) :
      relativeFloor ε P H i x = condBitOn P (earlier H i ∪ sameRow H i) i x true := by
    rw [split_row] at h ⊢
    have hle : marginalOn P H x ≤ marginalOn P (earlier H i) x :=
      sum_le_sum_of_subset_of_nonneg (fun y hy => mem_filter.mpr
        ⟨mem_univ _,fun j hj => (mem_filter.mp hy).2 j (mem_filter.mp hj).1⟩) (fun y _ _ => hp y)
    have hpos := ((mul_nonneg hε (marginalOn_nonneg hp (earlier H i) x)).trans_lt h).trans_le hle
    exact if_pos ((lt_div_iff₀ hpos).mpr h)
  have he := guarded_prediction hp sp hε (earlier H i) (sameRow H i) i _
    (relative_range hp ε H i) ha
  rw [split_row] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (same_card H i)) hε)

end
end Paper.RouteEstimates.Rectangle
